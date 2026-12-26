#!/bin/bash
# nz.sh tag seed k at parents.. : pause of k frames at frame "at" in each parent line (new program), random changes of the lead-in, wide search with moved frame numbers
cd "$(dirname "$0")"; export NP=1; T=$1; S=$2; K=$3; AT=$4; shift 4; mkdir -p G$T; i=0; SH=0
for F in $@; do n=$(./pins ${ROM:-contra.nes} ${STARTS:-contra.starts} $F $AT $K G$T/par$i.ev); [ "$n" = 0 ] && continue; [ $SH = 0 ] && SH=$n; [ $n != $SH ] && { echo "$F other length $n"; continue; }; while [ $(jobs -r | wc -l) -ge 6 ]; do sleep 0.5; done; (RND=${RN:-30000} ANY=$((S+i)) GE=1 LF=$((3484+SH)) KEEP=3 nice -n 15 ./varsh ${ROM:-contra.nes} ${STARTS:-contra.starts} G$T/par$i.ev $((3460+SH)) $((AT+SH+1)) G$T/v$i $((${TOT:-8000}/$#)) > G$T/v$i.log) & i=$((i+1)); done; wait
ls G$T/v*.ev > G$T.txt; echo "$T parents $i moved $SH variants $(wc -l < G$T.txt)"; bash nb.sh $T $S 0 $SH G$T.txt
