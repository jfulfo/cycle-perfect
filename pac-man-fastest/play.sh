#!/bin/sh
# Plays the fastest perfect game in stock MAME 0.289, in a new folder.
#   MAME=/path/to/mame ROMS=/folder/with/pacman.zip sh play.sh report NEWFOLDER         no window, a few minutes; prints score, lives and time
#   MAME=...           ROMS=...                     sh play.sh watch  NEWFOLDER [FROM]  in a window, 3 h 9 min; up to frame FROM as fast as the PC can
# watch takes no keyboard or joystick, so that no key can disturb the game: close the window with its X.
here=$(cd "$(dirname "$0")" && pwd); mode=$1; new=$2; rec=pacman-perfect-3h08m31s
case $mode in watch|report) ;; *) echo "watch or report?"; exit 1 ;; esac
[ -n "$MAME" ] && [ -n "$ROMS" ] || { echo "set MAME and ROMS"; exit 1; }
[ -n "$new" ] && [ ! -e "$new" ] || { echo "give the name of a folder that does not exist yet"; exit 1; }
(cd "$here" && sha256sum -c --quiet SHA256SUMS) || exit 1
mkdir -p "$new/cfg" && gzip -dc "$here/$rec.inputs.gz" > "$new/$rec.inputs" && cp "$here/pacman.cfg" "$new/cfg/" && cp "$here/check.lua" "$new/" && cd "$new" || exit 1
export INPUTS=$rec.inputs REPORT=report.txt FASTUNTIL=
set -- "${3:-480}" pacman -noreadconfig -rompath "$ROMS" -cfg_directory cfg -nvram_directory nvram -snapshot_directory snap \
  -state_directory sta -homepath . -skip_gameinfo -autoboot_script check.lua -autoboot_delay 0
if [ $mode = watch ]; then FASTUNTIL=$1; shift; exec "$MAME" "$@" -window -keyboardprovider none -mouseprovider none -joystickprovider none -lightgunprovider none; fi
shift; "$MAME" "$@" -video none -sound none -nothrottle > mame.txt 2>&1 || { cat mame.txt; exit 1; }
cat report.txt
