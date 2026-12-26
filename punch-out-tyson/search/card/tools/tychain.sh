#!/bin/sh
# the three legs one after the other: tychain.sh NAME RULE BEHIND     (BEHIND: a CUT: states so much damage behind the best are dropped)
N=$1; R=$2; export BEHIND=$3; K=local/x/key; B=local/tybell.rec; P=build/tyfull; run(){ nice -n 10 $P $K $R $B "$@"; }
# after a knockdown at clock T the clock runs again at T+1 (published: 1,045 -> 1,046, 1,682 -> 1,683)
rm -f local/x/$N.e1 local/x/$N.e2 local/x/$N.e3
MAXKD=1 KDS=0 EXITS=local/x/$N.e1 run 0 1060 local/x/$N.1.out > local/x/$N.1.log 2>&1 || exit 1
T1=$(sed -n 's/.*number 1 at \([0-9]*\) .*/\1/p' local/x/$N.1.out); python3 -I tools/tystart.py local/x/$N.e1 40 1 local/x/$N.s2 $T1 > local/x/$N.st; echo "first knockdown $T1" >> local/x/$N.st
MAXKD=2 KDS=1 EXITS=local/x/$N.e2 run $(($T1+1)) 1720 local/x/$N.2.out local/x/$N.s2 > local/x/$N.2.log 2>&1 || exit 2
T2=$(sed -n 's/.*number 2 at \([0-9]*\) .*/\1/p' local/x/$N.2.out); python3 -I tools/tystart.py local/x/$N.e2 56 2 local/x/$N.s3 $T2 >> local/x/$N.st; echo "second knockdown $T2" >> local/x/$N.st
KDS=2 LEG=2 LEGFILE=local/x/$N.leg run $(($T2+1)) 1809 local/x/$N.3.out local/x/$N.s3 > local/x/$N.3.log 2>&1 || exit 3
cat local/x/$N.s3 local/x/$N.leg > local/x/$N.s4; KDS=2 run 1810 2400 local/x/$N.4.out local/x/$N.s4 > local/x/$N.4.log 2>&1 || exit 4; echo ready >> local/x/$N.st
