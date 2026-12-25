#!/bin/sh
# mame/playback.sh FILE.inp FRAMES OUT   (Git Bash) plays MAME's own input recording with stock MAME; the script only watches and touches no input. Needs MAME, ROMS.
here=$(cd "$(dirname "$0")" && pwd); [ ! -e "$3" ] || { echo "$3 exists"; exit 1; }; mkdir -p "$3"; w(){ command -v cygpath >/dev/null && cygpath -m "$1" || echo "$1"; }
o=$(w "$(cd "$3" && pwd)"); cp "$1" "$o/play.inp"; cp "$here/score.lua" "$o/"; : > "$o/empty.in"; export DKW="$o" DKI="$o/empty.in" DKN="$2" DKP=1
"$MAME" dkong -noreadconfig -rompath "$(w "$ROMS")" -video none -sound none -nothrottle -skip_gameinfo -cfg_directory "$o/cfg" -nvram_directory "$o/nvram" -homepath "$o" -snapshot_directory "$o/snap" -state_directory "$o/sta" -input_directory "$o" -playback play.inp -autoboot_script "$o/score.lua" -autoboot_delay 0 > "$o/log.txt" 2>&1; tail -2 "$o/log.txt"; cat "$o/result.txt"
