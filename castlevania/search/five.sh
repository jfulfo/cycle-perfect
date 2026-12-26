#!/bin/bash
# five.sh SECONDS ROUND NREG NEND
cd "$(dirname "$0")"; ROM=${ROM:-cv.nes}; STATES=${STATES:-states} # ROM = the game file, STATES = folder written by rec.lua
printf "\050\043\000\000\000\000\000\000\000\000\000\000" > empty.in2 # frame 9,000, no buttons
rm -f ovl3 ovl4
g++ -fpermissive -O2 -march=native -w -I../../tools/search/nes -o ovl3 ovl3.cpp 2>&1 | grep error | head -5
g++ -fpermissive -O2 -march=native -w -I../../tools/search/nes -o ovl4 ovl4.cpp 2>&1 | grep error | head -5
[ -x ovl3 ] && [ -x ovl4 ] || { echo "build failed finished"; exit; }
mkdir -p tab/o4 tab/o2 tab/o5
S=$1; R=$2; p=1
while [ $p -le $3 ]; do
 L="$(ls tab/cl12/r1_*_b5_*.inp tab/o4/*_pad*.inp 2>/dev/null | shuf -n 220 --random-source=<(yes $R$p)) $(cat tab/padhits.txt 2>/dev/null)"
 timeout $((S+60)) nice -n 15 ./ovl3 $ROM $STATES $S $((R*10+p)) tab/o4/r${R}_$p empty.in2 -1 680 $L > tab/o4/log${R}_$p.txt 2>&1 & p=$((p+1)); done
O="$(cat tab/padhits.txt 2>/dev/null) $(ls tab/cl12/r1_*_b5_*.inp | shuf -n 420 --random-source=<(yes $R)) $(ls tab/o4/*_pad*.inp) $(ls tab/o5/*_top*.inp 2>/dev/null | shuf -n 500 --random-source=<(yes $R))"
while [ $p -le $(($3+$4)) ]; do timeout $((S+60)) nice -n 15 ./ovl4 $ROM $STATES $S $((R*10+p)) tab/o5/r${R}_$p $O > tab/o5/log${R}_$p.txt 2>&1 & p=$((p+1)); done
wait
cat tab/o4/log${R}_*.txt tab/o5/log${R}_*.txt | cut -c1-2500
echo finished
