#!/bin/sh
# control: every leg from the published run's own start state: typubrun.sh NAME RULE BEHIND
N=$1; export BEHIND=$3; K=local/x/key; B=local/tybell.rec;
P=${P:-build/tyfull}; rm -f local/x/$N.leg
MAXKD=2 KDS=1 EXITS=local/x/$N.e2 nice -n 10 $P $K $2 $B 1046 1720 local/x/$N.2.out local/x/pub2.st > local/x/$N.2.log 2>&1
KDS=2 LEG=2 LEGFILE=local/x/$N.leg nice -n 10 $P $K $2 $B 1683 1809 local/x/$N.3.out local/x/pub3.st > local/x/$N.3.log 2>&1
cat local/x/pub3.st local/x/$N.leg > local/x/$N.s4; KDS=2 nice -n 10 $P $K $2 $B 1810 2400 local/x/$N.4.out local/x/$N.s4 > local/x/$N.4.log 2>&1; echo ready > local/x/$N.st
