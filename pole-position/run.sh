#!/bin/bash
# run.sh MAME ROMFOLDER [more MAME options] : starts MAME once for 20 s (the game sets up its battery memory), then plays the whole game. Without -video none you can watch.
# The game takes no keyboard or joystick, so that no key can disturb it: close the window with its X.
M=$(realpath "$(command -v "$1")") || exit 1; R=$(realpath "$2") || exit 1; shift 2; cd "$(dirname "$0")" || exit 1; N=run_$(date +%s); mkdir -p $N/cfg; cp cfg/poleposa2.cfg $N/cfg/
case "$(uname -s)" in MINGW*|MSYS*|CYGWIN*) R=$(cygpath -w "$R");; esac
o=(poleposa2 -rompath "$R" -cfg_directory $N/cfg -nvram_directory $N/nv -state_directory $N/st -snapshot_directory $N -autoboot_delay 0)
"$M" "${o[@]}" -video none -sound none -nothrottle -seconds_to_run 20 >/dev/null 2>&1
"$M" "${o[@]}" -window -keyboardprovider none -mouseprovider none -joystickprovider none -lightgunprovider none "$@" -autoboot_script play.lua -seconds_to_run 248
echo "picture: $N/end.png"
