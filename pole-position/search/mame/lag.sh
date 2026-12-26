#!/bin/bash
# lag.sh Q|R LIST START-SCHEDULE SECONDS : lever-lag schedule for one input list; for R the qualifying list and its schedule come from QIN, QLGS
here=$(cd "$(dirname "$0")" && pwd); W=$1; L=$2; G=${3:--9:1}; T=$4
for n in $(seq 1 ${N:-16}); do
 if [ $W = Q ]; then export QIN=$L QLGS=$G; else export IN=$L LGS=$G; fi
 STOP=1 CFG=cfg_lever TO=170 L=replay.lua X=14000 K=600 LA=1 LB=8 OUT=hs bash "$here/run.sh" poleposa2 $T > hs.txt
 grep ERR hs.txt; m=$(grep "^T tick [0-9]* $W" hs.txt | head -1); if [ -z "$m" ]; then grep "list done" hs.txt; echo "OK $G"; exit 0; fi
 set -- $m; K=$3; cur=${G##*:}; echo "$m (lag $cur)"
 l=${G##*,}; if [ "$cur" = 2 ] && [ "${l%%:*}" = "$((K-1))" ]; then echo "CONFLICT at tick $((K+1)): GE=$((K+2)) so far $G"; exit 1; fi
 if [ "$cur" = 2 ]; then G="$G,$((K-1)):1"; else
  a=$(awk -v k=$((K-1)) '$1==k&&NF>5{print $5}' $L); b=$(awk -v k=$((K-2)) '$1==k&&NF>5{print $5}' $L)
  if [ "$a" = "$b" ]; then G="$G,$((K-2)):2"; else echo "CONFLICT at tick $K: GE=$((K+1)) so far $G"; exit 1; fi; fi
done; echo "so far $G"
