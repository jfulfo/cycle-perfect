#!/bin/sh
# tools/race.sh ROUTE LEVEL OUT [THREADS]: checks the route, then runs bin/race on THREADS (8) parts until the first gain; writes OUT.
R=$1; L=$2; O=$3; N=${4:-8}; D=.tmp/race_$$; mkdir -p $D; T0=$(date +%s); P=""
./bin/check $R 0 || echo "WARNING: fruit problems above: some delays will change the score"
q=0; while [ $q -lt $N ]; do nice -n 5 stdbuf -oL ./bin/race $R $L $D/$q.mov 14400 $((q*6)) $((N*6)) > $D/$q.txt 2>&1 & P="$P $!"; q=$((q+1)); done
while :; do sleep 1; H=$(grep -l '^\*\*\*' $D/*.txt | head -1); [ -n "$H" ] && break; A=0; for p in $P; do kill -0 $p 2>/dev/null && A=1; done; [ $A = 0 ] && break; done; sleep 1
for p in $P; do kill $p 2>/dev/null; done; head -n 2 $D/0.txt; if [ -n "$H" ]; then grep -h -m1 '^\*\*\*' $H; [ -f ${H%.txt}.mov ] && cp ${H%.txt}.mov $O && ls -l $O; else echo "no gain"; tail -qn 1 $D/*.txt; fi; echo "$(( $(date +%s)-T0 )) seconds"
