#!/bin/bash
# climbng.sh WORKER: the same climbing with harmless ghosts, to see how low the walk alone can go (search result, no bound)
ulimit -v 420000; export DIP=CD NOG=1; W=$1; RANDOM=$((W*277+$(date +%s)%10000)); pk(){ local a=($@); echo ${a[$((RANDOM%${#a[@]}))]}; }
while [ ! -f stopng ]; do h=$((RANDOM%10)); p=tmp/cn$W.pre.mov; o=tmp/cn$W.out.mov; cp ng/$h.mov $p; T=$(($(stat -c %s $p)/2)); rm -f $o; PT=$((RANDOM%(T-150)));
 for ten in $(pk 0 1 2 3 4 5 6 7 8 9); do env TEN=$ten QF=$(pk 0.3 0.5 0.8) DL=0 FE=0 FX=$(pk 0 70 70 120) FP=$(pk 0 60 120) ZK=$(pk 0 0 20) PRE=$p PT=$PT SIDE=$(pk 0 1 1 1 3 6) ./beam21k data/L22.bin $o $(pk 200 400 800) $(pk 1 1 2) $RANDOM $(pk 1 3 10) 1 > tmp/cn$W.log 2>&1; done; [ -s $o ] && { cp $o ng/$h.mov; echo "$(date +%T) $h $T -> $(($(stat -c %s $o)/2)) from $PT TEN $ten" >> data/climbng.log; }; done
