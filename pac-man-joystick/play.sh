#!/bin/sh
# Plays the joystick-only game and its control in stock MAME 0.289, in a new folder.
#   MAME=/path/to/mame ROMS=/folder/with/pacman.zip sh play.sh short NEWFOLDER         both up to the second energizer of level 9, no window, under a minute
#   MAME=...           ROMS=...                     sh play.sh whole NEWFOLDER         both whole games, no window, some minutes
#   MAME=...           ROMS=...                     sh play.sh watch NEWFOLDER [FROM]  the game in a window; up to frame FROM as fast as the PC can (44900: shortly before level 9)
# watch takes no keyboard or joystick, so that no key can disturb the game: close the window with its X.
# short and whole compare the result with the published one, print OK or FAILED, and return 1 if it failed.
here=$(cd "$(dirname "$0")" && pwd); mode=$1; new=$2; from=${3:-44900}
game=pacman-joystick-3337380; control=pacman-joystick-control-3327580
case $mode in short|whole|watch) ;; *) sed -n 2,7p "$0"; exit 1 ;; esac
[ -n "$MAME" ] && [ -n "$ROMS" ] || { echo "set MAME and ROMS"; exit 1; }
[ -n "$new" ] && [ ! -e "$new" ] || { echo "give the name of a folder that does not exist yet"; exit 1; }
(cd "$here" && sha256sum -c --quiet SHA256SUMS) || exit 1
mkdir -p "$new" && cp "$here/check.lua" "$new/" && for i in $game $control; do gzip -dc "$here/recordings/$i.inputs.gz" > "$new/$i.inputs" || exit 1; done && cd "$new" || exit 1

run() {   # run RECORDING OPTIONS...
  rec=$1; shift; export INPUTS=$rec.inputs REPORT=$rec.txt
  "$MAME" pacman -noreadconfig -rompath "$ROMS" -cfg_directory cfg -nvram_directory nvram -snapshot_directory snap -state_directory sta \
    -homepath . -skip_gameinfo -autoboot_script check.lua -autoboot_delay 0 "$@" > mame.txt 2>&1 || { cat mame.txt; exit 1; }
}
if [ $mode = watch ]; then export FASTUNTIL=$from SHORT=; run $game -window -keyboardprovider none -mouseprovider none -joystickprovider none -lightgunprovider none; cat $game.txt; exit; fi
export FASTUNTIL=; if [ $mode = short ]; then export SHORT=1; a=140010; b=130210; what="score after the second energizer of level 9"
else export SHORT=; a=3337380; b=3327580; what="score at the end of the game"; fi
bad=0
for i in "$game|wrong additions: 1; $what: $a" "$control|wrong additions: 0; $what: $b"; do
  rec=${i%%|*}; want=${i#*|}; run $rec -video none -sound none -nothrottle
  echo "== $rec"; cat $rec.txt
  if [ "$(tail -n 1 $rec.txt)" = "$want" ]; then echo "OK"; else echo "FAILED, it should be: $want"; bad=1; fi
done
exit $bad
