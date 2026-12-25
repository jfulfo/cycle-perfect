#!/bin/sh
# All hit states and all states after a count of the relaxed fight, whatever the waits: closure (tools/clos2.cpp) and count search (tools/count3.cpp) in turn, until a round of
# counts gives no new state. usage: tools/closall.sh OUT LOG2TABLE THREADS     (start in the project folder, from nothing; can be started again and goes on)
export PATH=/usr/local/bin:/usr/bin:/bin; o=$1;
die(){ echo "ALARM $1"; exit 1; }
[ -e $o.rs ] || : > $o.rs
r=$(cat $o.round 2>/dev/null || echo 1)
while :; do
  while :; do KDFILE=$o.kd DEAD=1 KEYBYTES=RS build/clos4 local/in1.bin $2 $3 $o 1500 $o.rs > $o.part 2>&1; cat $o.part >> $o.log
    grep -qE "special|bad|STOPPED" $o.part && die "in the closure, see $o.log"; grep -q "^CLOSED" $o.part && break; grep -q "^SAVED" $o.part || die "closure ended without a result"; done
  n=$(wc -c < $o.kd); m=$(cat $o.kn 2>/dev/null || echo 0); [ "$n" = "$m" ] && { echo "COMPLETE after $r rounds: $(grep '^all' $o.part)"; exit 0; }
  build/count4 local/in1.bin $o.kd $3 $o.res 1 200000000 > $o.cpart 2>&1; cat $o.cpart >> $o.log
  grep -q "^COMPLETE" $o.cpart || die "count not complete"; grep "special" $o.cpart | grep -qv "special 253:" && die "in the count"
  cp $o.res $o.rs; echo $n > $o.kn; r=$((r+1)); echo $r > $o.round; echo "round $r: $((n/2051)) knockdown pictures, $(grep '^COMPLETE' $o.cpart)"
done
