#!/bin/sh
# The independent check: the second emulator and model (folder check/) against a finished search. First: sh tools/repeat.sh local/run 2382 14, then sh tools/export.sh local/run.
# For data from the changed start of our first run set OTHERBELL=1.
# usage: sh tools/check.sh THREADS [quick]     quick: only samples of the lists and classes. Logs in local/check/. Not in it: comparisons with the published movie, and the controls.
export PATH=/usr/local/bin:/usr/bin:/bin; t=${1:-4}; o=local/check; mkdir -p build $o; [ -f local/format/states.bin ] || { echo "run tools/export.sh first"; exit 1; }
for x in clo cnt stun lis1 mem cert; do g++ -O3 -march=native -w -std=c++20 -pthread -o build/chk_$x check/$x.cpp check/em.cpp || exit 1; done
if [ "$2" = quick ]; then n=60; k=60; c=100; else n=99999; k=99999; c=99999; fi
build/chk_cert 2382 2383 > $o/cert.txt 2>&1                                             # last step: bounds, and does any line of hits end by 2,382?
OUT=$o/falls.bin build/chk_clo $t 1 600 > $o/closed_set.txt 2>&1              # the whole closed set again, 21 button settings (second argument 0: all 2,592)
build/chk_cnt $o/falls.bin 1 $t 200000000 > $o/counts.txt 2>&1                # counts after falls; HOLES 64 and 128 for Mac are expected, see MISTAKES_AND_CHECKS.md
SHUF=5 build/chk_lis1 $t 1 s 0 9 60000000 > $o/lists_start.txt 2>&1           # lists: s start, p ordinary, a every arrival, x across 1:30
SHUF=5 build/chk_lis1 $t 1 p 0 $n 60000000 > $o/lists_p.txt 2>&1
[ "$2" = quick ] || { build/chk_lis1 $t 1 a 0 $n 60000000 > $o/lists_a.txt 2>&1; build/chk_lis1 $t 1 x 0 $n 60000000 > $o/lists_x.txt 2>&1; }
build/chk_mem $t 30 0 $c > $o/classes.txt 2>&1                                # do all members of a class have the same next 30 frames?
build/chk_stun $t 1 > $o/stun.txt 2>&1                                         # can Mac fall while Tyson's stun countdown runs?
grep -hE '^(COMPLETE|hit states:|lists |30 frames|limit|  lines kept|states with the countdown|fall states of Mac)|fell, part|cannot|^no ' $o/*.txt
