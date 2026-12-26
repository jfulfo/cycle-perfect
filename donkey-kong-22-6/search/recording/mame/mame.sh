#!/bin/sh
# Runs stock MAME on "dkong" with an empty configuration in a fresh folder. Needs MAME=path of the mame program and ROMS=folder with dkong.zip.
#   mame.sh playback FILE.inp SECONDS OUT          no script at all; MAME writes a picture of the last frame when SECONDS are over
#   mame.sh watch    FILE.inp SECONDS OUT [FRAMES] same, with a script that only reads memory and writes OUT/result.txt (hash after FRAMES frames)
#   mame.sh play     NAME OUT [FRAMES] [CHANGE]    plays NAME.in (and NAME.poke if there is one) through the input ports; CHANGE = "frame value" alters one input
#   mame.sh record   NAME OUT                      same, and records OUT/run.inp
#   mame.sh dump     NAME FRAMES OUT               writes RAM 6000-6BFF and 7400-77FF at every NMI entry, for bin/cmp_ram
set -e; here=$(cd "$(dirname "$0")" && pwd); mode=$1; shift
w(){ if command -v cygpath >/dev/null; then cygpath -m "$1"; else echo "$1"; fi; }
run(){ o=$1; shift; "$MAME" dkong -noreadconfig -rompath "$(w "$ROMS")" -video none -sound none -nothrottle -skip_gameinfo -cfg_directory "$o/cfg" -nvram_directory "$o/nvram" -homepath "$o" -snapshot_directory "$o/snap" -state_directory "$o/sta" -input_directory "$o" "$@" > "$o/log.txt" 2>&1 || true; tail -3 "$o/log.txt"; }
fresh(){ [ ! -e "$1" ] || { echo "$1 exists already"; exit 1; }; mkdir -p "$1"; o=$(w "$(cd "$1" && pwd)"); export DKW="$o"; }
case $mode in
playback) fresh "$3"; cp "$1" "$o/run.inp"; run "$o" -seconds_to_run $2 -playback run.inp ;;
watch) fresh "$3"; cp "$1" "$o/run.inp"; cp "$here/watch.lua" "$o/"; export DKN=${4:-0}; run "$o" -seconds_to_run $2 -playback run.inp -autoboot_script "$o/watch.lua" -autoboot_delay 0; cat "$o/result.txt" ;;
play|record|dump) n=$1; if [ $mode = dump ]; then export DKN=$2; fresh "$3"; s=dump.lua; else fresh "$2"; s=play.lua; export DKN=${3:-0} DKE="$4" DKS=1; fi
  cp "$n.in" "$o/movie.in"; export DKI="$o/movie.in"; if [ -f "$n.poke" ]; then cp "$n.poke" "$o/movie.poke"; export DKP="$o/movie.poke"; fi; cp "$here/$s" "$o/"
  x=; [ $mode = record ] && x="-record run.inp"; run "$o" -autoboot_script "$o/$s" -autoboot_delay 0 $x; [ $mode = dump ] || cat "$o/result.txt" ;;
esac
