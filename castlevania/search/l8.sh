#!/bin/bash
# l8.sh SECONDS ROUND : from the 4:34 movie at 9,115 (weapon with icon 89), buttons only. 1-3: goal 1 (X before the points near 4C), 4-6: goal 2 (long frames with points)
cd "$(dirname "$0")"; ROM=${ROM:-cv.nes}; STATES=${STATES:-states} # ROM = the game file, STATES = folder written by rec.lua
# MOVIE = the buttons of the 4:34 movie from frame 9,000 on (see README.md)
g++ -O2 -march=native -w -I../../tools/search/nes -o cl8 cl8.cpp
mkdir -p tab/cl12
P=$(($2 - 1))
run() { GOAL=$3 PRE=${MOVIE:-m9000.inp}:9115 POP=tab/cl12/r${P}_$1.pop timeout 590 nice -n 15 ./cl8 $ROM $STATES $4 $2$1 tab/cl12/r$2_$1 - 9000 > tab/cl12/log_$2_$1.txt 2>&1; }
run 1 $2 1 $1 &
run 2 $2 1 $1 &
run 3 $2 1 $1 &
run 4 $2 2 $1 &
run 5 $2 2 $1 &
run 6 $2 2 $1 &
wait
cat tab/cl12/log_$2_[1-6].txt | cut -c1-700
echo finished
