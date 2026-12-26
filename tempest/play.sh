#!/bin/sh
# Plays the recordings in stock MAME 0.289, in a new folder.
#   MAME=/path/to/mame ROMS=/folder/with/tempest1.zip sh play.sh check NEWFOLDER          recording 1, no window, about a minute; compares and prints OK or FAILED
#   MAME=...           ROMS=...                       sh play.sh both NEWFOLDER           both recordings and the control, no window, about three minutes
#   MAME=...           ROMS=...                       sh play.sh watch NEWFOLDER [FROM]   recording 1 in a window; up to frame FROM as fast as the PC can (45000: the last 40 seconds stay; 1: all 13 minutes)
# watch takes no keyboard or joystick, so that no key can disturb the game: close the window with its X.
# The control is recording 1 without one shot, the button press in frame 46562: our program must not run then.
here=$(cd "$(dirname "$0")" && pwd); mode=$1; new=$2; from=${3:-45000}; CONTROL=${CONTROL:-46562}
case $mode in check|both|watch) ;; *) sed -n 2,7p "$0"; exit 1 ;; esac
[ -n "$MAME" ] && [ -n "$ROMS" ] || { echo "set MAME and ROMS"; exit 1; }
[ -n "$new" ] && [ ! -e "$new" ] || { echo "give the name of a folder that does not exist yet"; exit 1; }
(cd "$here" && sha256sum -c --quiet SHA256SUMS) || exit 1
mkdir -p "$new" && cp "$here/play.lua" "$new/" && for i in 1 2; do gzip -dc "$here/recordings/tempest-$i.inputs.gz" > "$new/tempest-$i.inputs" || exit 1; done && cd "$new" || exit 1

run() {   # run RECORDING OPTIONS...  Every run has its own folder: the machine starts without saved scores
  rec=$1; shift; mkdir $rec; cd $rec || exit 1; export INPUTS=../$rec.inputs REPORT=report.txt
  "$MAME" tempest1 -noreadconfig -rompath "$ROMS" -cfg_directory cfg -nvram_directory nvram -snapshot_directory . -state_directory sta \
    -homepath . -skip_gameinfo -autoboot_script ../play.lua -autoboot_delay 0 "$@" > mame.txt 2>&1 || { cat mame.txt; exit 1; }
  cd ..
}
if [ $mode = watch ]; then export MODE=watch FASTUNTIL=$from; run tempest-1 -window -keyboardprovider none -mouseprovider none -joystickprovider none -lightgunprovider none; exit; fi
export MODE=check; bad=0; list="tempest-1|running"
if [ $mode = both ]; then
  awk -v f="$CONTROL" 'NR == f {print "0" substr($0, 2, 1); next} {print}' tempest-1.inputs > control.inputs
  list="$list tempest-2|running control|not"
fi
for i in $list; do
  rec=${i%%|*}; want="own program: running"; [ "${i#*|}" = running ] || want="own program: not running"
  run $rec -video none -sound none -nothrottle
  echo "== $rec"; cat $rec/report.txt
  if [ "$(tail -n 1 $rec/report.txt)" = "$want" ]; then echo "OK"; else echo "FAILED, it should be: $want"; bad=1; fi
done
exit $bad
