#!/bin/bash
# l6.sh LW FP B SEED NOISE: one try of the long turn, checked by chain256
ulimit -v 700000; export DIP=CD; o=tmp/l6_$1.$2.$3.$4.$5; r=$(CW=0 LW=$1 FP=$2 FRUIT=1 END=1 ./beam256b tmp/st6.bin $o.mov $3 $4 $5 | tail -1); echo "$r LW $1 FP $2 B $3 seed $4 noise $5 $o"
