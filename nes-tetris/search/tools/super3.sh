#!/bin/bash
# The last 44,000 pieces again, from a rebuilt state (tools/rewind.cpp), with the sign of the overrun steering corrected.
# Several continuations side by side, each in its own folder; the first that closes the loop is taken, and only that one is checked.
# usage: ROM=your_dump TABLE=crash-table tools/super3.sh CK MOVIE SEEDS...    results: $F/RESULT.txt, last word ACCEPTED or REFUSED before the margins are measured
# The variables have the real values as defaults; a test can set others. WANT: state bytes that may change over the loop: none.
cd "$(dirname "$0")/.."; CK=$1 MV=$2; shift 2; : ${F:=.tmp/final} ${C:=.tmp/cont_} ${RUN:=build/run} ${CYC:=32} ${WANT:=0}; mkdir -p $F; exec 9>$F/lock; flock -n 9 || exit 0
R=${ROM:?} B=${TABLE:?}; say(){ echo "$(date +%T) $*" >> $F/RESULT.txt; }
one(){ D=$C$1; if [ ! -s $D/ck.bin ]; then mkdir -p $D; cp $MV $D/in.bin; cp $CK $D/ck.bin; fi; t=0; while [ $t -lt 40 ] && [ ! -s $F/ends.txt ]; do t=$((t+1))
  SALT=$(($1+10*t)) nice -n 5 stdbuf -oL $RUN $R $B $D 32 >> $D/log.txt 2>&1 9>&- & echo $! > $D/pid; wait $!; r=$?; echo "ended with code $r" >> $D/log.txt; grep -q "LOOP CLOSED" $D/log.txt && return; [ $r = 5 ] && [ -f $D/late.bin ] && cp $D/late.bin $D/ck.bin; [ $r -gt 128 ] && return; done; }
if ! [ -s $F/movie.bin ]; then say "continuations started: $*"; for s in "$@"; do one $s 9>&- & done
  while :; do W=; for s in "$@"; do grep -q "LOOP CLOSED" $C$s/log.txt 2>/dev/null && W=$s && break; done; [ -n "$W" ] && break; [ -z "$(jobs -r)" ] && { say "NO CONTINUATION CLOSED"; exit 1; }; sleep 3; done
  for s in "$@"; do [ $s = $W ] || kill $(cat $C$s/pid) 2>/dev/null; done; sleep 3; D=$C$W; L=$(grep "LOOP CLOSED" $D/log.txt | tail -n 1); say "continuation $W: $L"
  A=$(echo "$L" | sed 's/.*(\([0-9]*\)\.\.\([0-9]*\)).*/\1/'); E=$(echo "$L" | sed 's/.*(\([0-9]*\)\.\.\([0-9]*\)).*/\2/'); cp $D/log.txt $F/log.txt; echo "$A $E" > $F/ends.txt; head -c $E $D/in.bin > $F/m.tmp; mv $F/m.tmp $F/movie.bin; sha256sum $F/movie.bin >> $F/RESULT.txt; fi
[ -n "$COPYONLY" ] && exit 0
read A E < $F/ends.txt
V(){ build/verify $R $F/movie.bin $A $E $1 $2 $3 > $F/verify_$1_$2_$3.txt 2>&1; say "separate replay align $1 fill $2 rule $3: $(tail -n 1 $F/verify_$1_$2_$3.txt)"; }
( build/predict $R $F/movie.bin $A $E $CYC > $F/predict.txt 2>&1; say "full run: $(tail -n 1 $F/predict.txt)" ) & V 0 0 0 &
wait; if tail -n 1 $F/predict.txt | grep -q "PREDICTION EXACT: .*bytes, $WANT predicted to change, 0 predicted wrongly" && tail -n 1 $F/verify_0_0_0.txt | grep -q " bytes, $WANT different"; then say "ACCEPTED: prediction exact, separate replay as wanted, $WANT bytes changed"
else say "REFUSED"; exit 2; fi
V 1 0 0 & V -1 0 1 & V 1 255 1 & wait
nice build/scan $R $F/movie.bin 600 ${SCANEND:-$E} 5 > $F/scan.txt 2>&1; say "every-frame margins: $(grep 'all levels by margin' $F/scan.txt)"
say "ALL STEPS DONE"
