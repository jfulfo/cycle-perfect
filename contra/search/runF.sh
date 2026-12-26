#!/bin/bash
# runF.sh first n seconds "files" lo hi keepn : heavy moments on screen 3 with the code in place that begin at frames lo..hi (song window)
cd "$(dirname "$0")"; ls $4 > lF$1.txt; for ((i=0;i<$2;i++)); do s=$(($1+i)); F=$(sed -n "$((i%$(wc -l < lF$1.txt)+1))p" lF$1.txt); SAFE=3 FLO=$5 FHI=$6 PROG=1 SMIN=2 SMAX=3 KEEP=3 START=$F nice -n 15 ./nestA2 ${ROM:-contra.nes} ${STARTS:-contra.starts} 1 2 $s $3 K$s $7 > K$s.log & done; wait
for ((i=0;i<$2;i++)); do s=$(($1+i)); echo "$s $(grep PERSCREEN K$s.log | cut -d: -f2 | tr '\n' ' ') $(grep -o 'saved.*' K$s.log)"; done
