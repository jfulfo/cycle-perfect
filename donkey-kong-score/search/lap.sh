#!/bin/sh
# lap.sh START THREADS : builds a lap of 589,824 frames from the end of movie START (frame counter 2, difficulty 1) up to the pool for bin/close. Everything in work/L*
# 2,000,000 points: 6,656 awards of 300 and 32 of 100
set -e
S=$1; T=$2; N0=$(($(stat -c %s $S)/2)); END=$((N0+589824)); echo "start frame $N0, end of the lap $END"
pts(){ set -- $(bin/f_awards $1 $N0); echo $1; }; hun(){ set -- $(bin/f_awards $1 $N0); echo $2; }
[ -f work/L1.in ] || KB=60 KA=400 bin/f_beam $S work/L1 $((N0+9602)) 10 $T 1 > work/L1.log 2>&1
trip(){ for s in 1 2 3 4 5 6; do N100=$4 bin/f_trip $1 $2 $3 200 $T $s 260 > $2.log 2>&1 && return 0; done; echo "trip failed: $2"; exit 1; }
[ -f work/L2.in ] || trip work/L1.in work/L2 1 16
[ -f work/L3.in ] || trip work/L2.in work/L3 3 16
bin/f_awards work/L3.in $N0
n=$(($(stat -c %s work/L3.in)/2)); [ "$(hun work/L3.in)" = 32 ] || { echo "not 32 awards of 100"; exit 1; }
PRE=20; E=$((END-30-32*PRE))
R=$((2000000-$(pts work/L3.in))); echo "last part: frames $n to $E, $R points, PRE=$PRE"; echo "$E $PRE" > work/L4.par
LASTX=$(bin/f_cell $S 620B) PTS=$R KB=60 KA=400 bin/f_beam work/L3.in work/L4 $E 10 $T 1 > work/L4.log 2>&1
bin/f_awards work/L4.in $N0
