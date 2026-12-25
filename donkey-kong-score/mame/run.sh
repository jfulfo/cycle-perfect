#!/bin/sh
# mame/run.sh FILE.in OUT [record]   (Git Bash) plays FILE.in in stock MAME with an empty configuration, prints OUT/result.txt.
# Needs MAME=mame.exe, ROMS=folder with dkong.zip. Controls: DKE="frame value", DKX=frame, DKN=frames (see score.lua). record: also writes OUT/run.inp
here=$(cd "$(dirname "$0")" && pwd); [ ! -e "$2" ] || { echo "$2 exists"; exit 1; }; mkdir -p "$2"; w(){ command -v cygpath >/dev/null && cygpath -m "$1" || echo "$1"; }
o=$(w "$(cd "$2" && pwd)"); cp "$1" "$o/movie.in"; cp "$here/score.lua" "$o/"; export DKW="$o" DKI="$o/movie.in"; x=; [ "$3" = record ] && x="-record run.inp"
"$MAME" dkong -noreadconfig -rompath "$(w "$ROMS")" -video none -sound none -nothrottle -skip_gameinfo -cfg_directory "$o/cfg" -nvram_directory "$o/nvram" -homepath "$o" -snapshot_directory "$o/snap" -state_directory "$o/sta" -input_directory "$o" -autoboot_script "$o/score.lua" -autoboot_delay 0 $x > "$o/log.txt" 2>&1; tail -2 "$o/log.txt"; cat "$o/result.txt"
