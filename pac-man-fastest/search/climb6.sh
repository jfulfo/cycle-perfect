#!/bin/bash
# climb6.sh: improves the long turn on level 256 from random points of eight plays in i6/
ulimit -v 600000; export DIP=CD; RANDOM=$(($(date +%s)%30000)); pk(){ local a=($@); echo ${a[$((RANDOM%${#a[@]}))]}; }
while [ ! -f stop6 ]; do I=i6/$((RANDOM%8)).mov; o=tmp/c6.out.mov; cp $I tmp/c6.pre.mov; T=$(($(stat -c %s $I)/2)); rm -f $o; PT=$((RANDOM%(T-60))); r=$(PRE=tmp/c6.pre.mov PT=$PT SIDE=$(pk 0 1 1 5) CW=0 LW=$(pk 3 4 5 6) FP=$(pk 0 15 30 60) FRUIT=1 END=1 ./beam256c tmp/st6.bin $o $(pk 500 1000 3000) $RANDOM $(pk 3 6 10 20) | tail -1); if [ -s $o ]; then cp $o $I; echo "$I $T from $PT: $r" >> data/climb6.log; fi; done
