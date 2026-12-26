#!/bin/bash
# allp.sh SECONDS NAME PARTS files
cd "$(dirname "$0")"; ROM=${ROM:-cv.nes}; STATES=${STATES:-states} # ROM = the game file, STATES = folder written by rec.lua
rm -f allp; g++ -fpermissive -O2 -march=native -w -I../../tools/search/nes -o allp allp.cpp 2>&1 | grep error | head -5
[ -x allp ] || { echo "build failed finished"; exit; }
mkdir -p tab/ap
S=$1; N=$2; P=$3; shift; shift; shift
L="$*"; [ -z "$L" ] && L="$(ls tab/o5/*_pads*.inp | grep -v END) $(cat tab/padhits.txt 2>/dev/null)"
for ((p=0;p<P;p++)); do timeout $S nice -n 15 ./allp $ROM $STATES $p $P tab/ap/$N $L > tab/ap/log_${N}_$p.txt 2>&1 & done
wait
cat tab/ap/log_${N}_*.txt | sort | cut -c1-260
echo finished
