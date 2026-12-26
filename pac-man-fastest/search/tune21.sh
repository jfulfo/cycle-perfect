#!/bin/bash
# tune21.sh NAME TEN SEED "ENV" B K NOISE: level 21+ board for one clock phase; checked in the emulator at that phase
ulimit -v ${VMJ:-450000}; n=$1; h=$2; s=$3; o=tmp/x_$n.$h.$s; env DIP=CD TEN=$h $4 ./beam21h data/L22.bin $o.mov $5 $6 $s $7 1 > $o.log 2>&1; echo "TEN $h $n s$s | $4 B $5 K $6 N $7 | $(tail -1 $o.log) | $(TEN=$h DIP=CD ./chk2 data/L22.bin $o.mov | tail -1)"
