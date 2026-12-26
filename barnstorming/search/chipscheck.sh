#!/bin/sh
# Is the assumption `Chips` of the Lean theorems true of a console?  About an hour. usage: chipscheck.sh ROM TABLES STELLA.so    (full paths)
# TABLES: local/tables.bin, made by ../check.sh. Build the checker first: lake build chipscheck (in the folder above).
# "noisy": the six bits that the TIA does not drive are random at every read.  "full": the function `next` of the theorems runs alongside.
cd "$(dirname "$0")"; ROM=$1; TAB=$2; SO=$3; H=${H:-../tools/tables}; T=../local/chips; mkdir -p $T; B=../.lake/build/bin/chipscheck
gcc -O2 -w -I$H -o $T/poke4 poke4.c -ldl || exit 1; gcc -O3 -march=native -w -I$H -o $T/trace $H/trace.c || exit 1
$T/trace $ROM ../runs/igt912.input ../runs/short913.input > $T/movies.txt; $T/trace $ROM random 74 60 > $T/r74.txt
echo "== the clause for the fire button as it was (whole byte holds still), bus bits as in Stella, then noisy"
$B $ROM old-clauses 3 $T/movies.txt; $B $ROM old-noisy-clauses 3 $T/movies.txt
echo "== Chips as it is now, noisy, next alongside: the movies"; $B $ROM noisy-full 3 $T/movies.txt
echo "== random contents of RAM, processor, timer, picture chip and beam at power-on"; $B $ROM power 3 200 255
echo "== random play, next alongside"; $B $ROM noisy-full 6 $T/r74.txt
echo "== random play, 60 games"
awk '$1==9999{g++} g<=30' $T/r74.txt > $T/r74a.txt; awk '$1==9999{g++} g>30' $T/r74.txt > $T/r74b.txt
$B $ROM noisy-clauses 99 $T/r74a.txt > $T/n2a.log & $B $ROM noisy-clauses 99 $T/r74b.txt > $T/n2b.log & wait; cat $T/n2a.log $T/n2b.log
echo "== contact tables against Stella: every goose entry; then random play in Stella, emulator and model"
$T/poke4 $ROM $TAB $SO geese 1 2>/dev/null | grep -v "^File open"; $T/poke4 $ROM $TAB $SO play 11 400 2>/dev/null | grep -v "^File open"   # Stella looks for a settings file
