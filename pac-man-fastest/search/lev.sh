#!/bin/bash
# lev.sh NAME LEVEL SEED "ENV" B K NOISE: one run of beame, checked in the emulator; the best movie of each level is kept as lv/bestL.mov
ulimit -v ${VMJ:-400000}; n=$1; l=$2; s=$3; o=tmp/v_$n.$l.$s; env DIP=CD $4 ./beamei data/L$l.bin $o.mov $5 $6 $s $7 1 > $o.log 2>&1; r=$(tail -1 $o.log); c=$(DIP=CD ./chk data/L$l.bin $o.mov | tail -1); T=$(echo "$c" | sed -n 's/.*last dot frame \([0-9]*\),.*/\1/p'); P=$(echo "$c" | sed -n 's/points \([0-9]*\),.*/\1/p')
echo "L$l $n s$s | $4 B $5 K $6 N $7 | $r | $c"
if [ -n "$T" ]; then ( flock 9; w=$(cat data/points.txt | awk -v l=$l '$1==l{print $2}'); b=$(awk '{print $1}' lv/best$l.txt 2>/dev/null || true); if [ "$P" = "$w" ] && [ $T -lt ${b:-99999} ]; then cp $o.mov lv/best$l.mov; echo "$T $P $c | $n s$s $4 B $5 K $6 N $7" > lv/best$l.txt; fi ) 9>lv/lock; fi
