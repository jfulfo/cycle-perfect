#!/bin/sh
# Plays a recording in stock MAME 0.289 with an empty configuration, in a new folder.
#   MAME=/path/to/mame ROMS=/folder/with/dkong.zip sh play.sh watch  NEWFOLDER    in a window, at normal speed: 66 minutes
#   MAME=...           ROMS=...                    sh play.sh fast   NEWFOLDER    no window, full speed; leaves a picture of the end in snap/
#   MAME=...           ROMS=...                    sh play.sh report NEWFOLDER    like `fast`, with report.lua, which only reads memory
# Add the word `second` at the end for the second recording.
here=$(cd "$(dirname "$0")" && pwd); mode=$1; new=$2
if [ "$3" = second ]; then rec=power-on_22-6_seven_second; end=3934; else rec=power-on_22-6_seven; end=3949; fi
[ -n "$MAME" ] && [ -n "$ROMS" ] && [ -n "$new" ] || { sed -n 2,6p "$0"; exit 1; }
[ ! -e "$new" ] || { echo "$new exists already; use a new folder, so that no old settings are read"; exit 1; }
(cd "$here" && sha256sum -c SHA256SUMS) || exit 1
mkdir -p "$new/inp" && cp "$here/$rec.inp" "$new/inp/" && cp "$here/report.lua" "$new/" && cd "$new" || exit 1
set -- dkong -noreadconfig -rompath "$ROMS" -input_directory inp -cfg_directory cfg -nvram_directory nvram -snapshot_directory snap \
  -state_directory sta -homepath . -skip_gameinfo -playback $rec.inp
case $mode in
  watch) exec "$MAME" "$@" ;;
  fast) exec "$MAME" "$@" -video none -sound none -nothrottle -seconds_to_run $end ;;
  report) HASH_FRAMES=239900 REPORT=report.txt "$MAME" "$@" -video none -sound none -nothrottle -seconds_to_run 3960 \
    -autoboot_script report.lua -autoboot_delay 0; cat report.txt ;;
  *) echo "watch, fast or report?"; exit 1 ;;
esac
