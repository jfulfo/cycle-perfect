#!/bin/bash
# A loop under branch rule 1 (a taken branch inside its page delays the NMI): the old movie replayed under that rule up to 1,364,100 pieces, then only the ending is searched again.
# One replay per power-on position; then continuations with different seeds from each one that kept the game position.   results: .tmp/r1/RESULT.txt
# usage: ROM=your_dump TABLE=crash-table tools/r1.sh CK MOVIE      MOVIE: the loop under rule 0; CK: the state in it with 43,900 pieces to go (tools/rewind.cpp)
cd "$(dirname "$0")/.."; mkdir -p .tmp/r1/src; F=.tmp/r1; exec 9>$F/lock; flock -n 9 || exit 0; R=${ROM:?} B=${TABLE:?}; say(){ echo "$(date +%T) $*" >> $F/RESULT.txt; }
[ -s $F/src/in.bin ] || { cp "$1" $F/src/gate.bin; cp "$2" $F/src/in.bin; }
start(){ D=$F/s_$1_$2_$3; mkdir -p $D; [ -s $D/ck.bin ] || { nice -n 5 build/retarget $R $F/src $D $1 $2 $3 1 > $D/start.txt 2>&1; say "dot $1 parity $2 flag $3: code $? $(tail -n 1 $D/start.txt)"; }; [ -s $D/ck.bin ] || return
  for s in $4; do close $1 $2 $3 $s & done; wait; }
close(){ S=$F/s_$1_$2_$3; D=$F/c_$1_$2_$3_$4; [ -s $D/ck.bin ] || { mkdir -p $D; cp $S/in.bin $D/in.bin; cp $S/ck.bin $D/ck.bin; }; t=0; while [ $t -lt 40 ] && [ ! -e $F/closed ]; do t=$((t+1))
  BRQ=1 PARX=$2 SALT=$(($4+10*t)) nice -n 5 stdbuf -oL build/run $R $B $D 32 >> $D/log.txt 2>&1 9>&- & echo $! > $D/pid; wait $!; r=$?; echo "ended with code $r" >> $D/log.txt; if grep -q "LOOP CLOSED" $D/log.txt; then say "$D: $(grep 'LOOP CLOSED' $D/log.txt | tail -n 1)"; echo $D >> $F/closed; return; fi
  [ $r = 5 ] && [ -f $D/late.bin ] && cp $D/late.bin $D/ck.bin; [ $r -gt 128 ] && return; done; }
say "started"; start -1 0 0 "1 2" 9>&- & start 0 0 0 "3 4" 9>&- & start -1 1 0 "5" 9>&- & start 1 0 0 "6" 9>&- & wait; say "ALL ENDED"
