#!/bin/sh
# Plays the recordings in our model of the Pac-Man board and compares the result with the published one: prints OK or FAILED, and returns 1 if one failed.
#   sh check.sh ROMS          recording A, its control, and recording B, each up to a few seconds after the wrong addition on level 9: about 10 seconds
#   sh check.sh ROMS whole    the three whole games: about 3 minutes
#   sh check.sh ROMS mame     our best MAME game in the same model, without and with the waits of the board: about 2 minutes
#   sh check.sh ROMS gates    the model of the gates beside the fast model, every instruction, 330 pictures around the wrong addition: about half a minute
# ROMS is the folder with your own pacman.zip, or with its files unpacked. Needs a C compiler (gcc or clang), for gates also C++; for a zip file unzip.
roms=$1; mode=${2:-short}; case $mode in short|whole|mame|gates) ;; *) roms= ;; esac
[ -n "$roms" ] || { sed -n 2,7p "$0"; exit 1; }
roms=$(cd "$roms" && pwd) || exit 1; cd "$(dirname "$0")" || exit 1
t=$(mktemp -d) || exit 1; trap 'rm -rf "$t"' EXIT
sha256sum -c --quiet SHA256SUMS || exit 1
mkdir "$t/rom" && for f in pacman.6e pacman.6f pacman.6h pacman.6j; do
  if [ -f "$roms/$f" ]; then cp "$roms/$f" "$t/rom/"; elif [ -f "$roms/pacman.zip" ]; then unzip -p "$roms/pacman.zip" $f > "$t/rom/$f"; else echo "no $f and no pacman.zip in $roms"; exit 1; fi || exit 1; done
(cd "$t/rom" && sha1sum -c --quiet) < rom.sha1 || { echo "these are not the files of the set pacman"; exit 1; }
${CC:-cc} -O3 -w -o "$t/play" play.c || exit 1
bad=0
verdict() { if [ "$1" = "$2" ]; then echo OK; else echo "FAILED, the last line should begin: $2"; bad=1; fi; echo; }
game() {   # game TEXT FILE EXPECTED OPTIONS...
  echo "== $1"; gzip -dc "$2" > "$t/in" || exit 1; want=$3; shift 3
  "$t/play" "$t/rom" "$t/in" "$@" > "$t/out" || exit 1; cat "$t/out"; got=$(tail -n 1 "$t/out"); verdict "${got%%; tunnel*}" "$want"
}
A=recordings/recording-a-3337680.inputs.gz; C=recordings/control-3327880.inputs.gz; B=recordings/recording-b-3337680.inputs.gz
case $mode in
short)
  game "recording A, tunnel byte never 1B" $A "end: 140,610 points, level 9; wrong additions 1" until=54400
  game "control: coin 5 pictures later" $C "end: 130,800 points, level 9; wrong additions 0" until=54400
  game "recording B, tunnel byte always 1B" $B "end: 140,580 points, level 9; wrong additions 1" until=54400 tunnel=always ;;
whole)
  game "recording A, tunnel byte never 1B" $A "end: 3,337,680 points, level 256; wrong additions 1"
  game "control: coin 5 pictures later" $C "end: 3,327,880 points, level 256; wrong additions 0"
  game "recording B, tunnel byte always 1B" $B "end: 3,337,680 points, level 256; wrong additions 1" tunnel=always ;;
mame)
  M=../pac-man/recordings/pacman-one-coin-3379260.inputs.gz
  game "our MAME game, no waits, as in MAME" $M "end: 3,379,260 points, level 256; wrong additions 9" switches=CD waits=0
  game "the same with the waits of the board: it goes wrong on level 1" $M "end: 2,190 points, level 1; wrong additions 0" switches=CD ;;
gates)
  ${CC:-cc} -O3 -w -c -o "$t/fast.o" gate/fast.c && ${CXX:-c++} -O3 -w -o "$t/compare" gate/compare.cpp "$t/fast.o" || exit 1
  for i in $A $C; do echo "== $i"; gzip -dc $i > "$t/in"; "$t/compare" "$t/rom" "$t/in" 330 53700 1 > "$t/out"; cat "$t/out"; got=$(cat "$t/out"); verdict "${got%%,*}" "EQUAL: pictures 53700 to 54030"; done ;;
esac
exit $bad
