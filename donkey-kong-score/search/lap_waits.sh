#!/bin/sh
# lap_waits.sh A0 DIR THREADS : a lap of 589,824 frames and 1,000,000 points in the model with the waits, built so that four settings (XW 2/3, NM 1/2, HV 304) see the same game all the time.
# A0: a movie that ends beside the pair with difficulty 1, no fire away, high score 999,900. Env PH, XW, NM, HV: the setting of the way from power-on; from the end of A0 on the bundle runs (BF).
A0=$1; D=$2; T=$3; mkdir -p $D; S=$D/X.in; date; N=""; export RB=24 BOOST=${BOOST:-2} OMP_NUM_THREADS=$T
R=${R:-r4} # which programs: r4 = four settings at once, r2 = two, r = one
SD=${SD:-0} # number added to every seed, for a second attempt
export BF=$(($(stat -c %s $A0)/2)); KBA="KB=${KB:-40} KA=${KA:-160}"
[ -f $D/A.in ] || env $KBA $N bin/${R}_beam $A0 $D/A $((BF+3168)) 10 $T $((SD+1)) > $D/A.log 2>&1
A=$D/A.in; [ -f $A ] || { echo "no run-up"; exit 1; }
# the start lies 2 frames before a question about a barrel, so many starts are lost at once: try until play goes on from one of them
for k in $(seq 1 60); do [ -f $S ] && break; PN=60000 bin/${R}_close pick $A $D/X0 $T $((SD+k)) > $D/pick.log 2>&1 || continue; env $KBA QUIET=0 timeout 40 bin/${R}_beam $D/X0.in $D/try $(($(stat -c %s $D/X0.in)/2+1280)) 10 $T 1 > $D/try.log 2>&1 && { cp $D/X0.in $S; tail -n 1 $D/pick.log; echo "start number $k lives on"; }; done
[ -f $S ] || { echo "no start that lives on"; exit 1; }
N0=$(($(stat -c %s $S)/2)); END=$((N0+589824)); PRE=20; E=$((END-30-32*PRE)); echo "bundle from $BF, start frame $N0, end of the lap $END"
pts(){ set -- $(bin/r_awards $1 $N0); echo $1; }; hun(){ set -- $(bin/r_awards $1 $N0); echo $2; }
class(){ set -- $(bin/r_cell $1 6203 620F); [ $2 = 1 ] && echo $((($1+1)%2)) || echo $(($1%2)); }
[ -f $D/L1.in ] || env $KBA $N bin/${R}_beam $S $D/L1 $((N0+9602)) 10 $T $((SD+1)) > $D/L1.log 2>&1
[ -f $D/L1.in ] || { echo "beam 1 failed"; exit 1; }
trip(){ for s in $(seq $((SD+1)) $((SD+8))); do N100=20 $N bin/${R}_trip $1 $2 $3 200 $T $s 260 > $2.log 2>&1 && return 0; done; rm -f $2.in; echo "trip failed: $2"; exit 1; }
[ -f $D/L2.in ] || trip $D/L1.in $D/L2 1; date
[ -f $D/L3.in ] || trip $D/L2.in $D/L3 3; date
[ "$(hun $D/L3.in)" = 40 ] || { echo "not 40 awards of 100"; exit 1; }
B=$D/L3.in; if [ "$(set -- $(bin/r_cell $B 6203); echo $1)" -lt 106 ]; then echo "Jumpman stands left of the pair: over it to the right"; for s in $(seq $((SD+1)) $((SD+9))); do [ -f $D/L3r.in ] && break; for fr in 1280 2560; do env $KBA KB=60 KA=400 PTS=300 bin/${R}_beam $B $D/L3t $(($(stat -c %s $B)/2+fr)) 20 $T $s > $D/L3r.log 2>&1 && [ "$(set -- $(bin/r_cell $D/L3t.in 6203); echo $1)" -ge 106 ] && { mv $D/L3t.in $D/L3r.in; break; }; done; done; B=$D/L3r.in; fi
[ -f $B ] || { echo "not back on the right side"; exit 1; }
if [ "$(class $B)" != "$(class $S)" ]; then echo "class differs: one sideways jump"; for s in $(seq $((SD+1)) $((SD+4))); do [ -f $D/L3h.in ] || $N bin/${R}_hop $B $(($(stat -c %s $B)/2)) $D/L3h $T $s > $D/L3h.log 2>&1; done; B=$D/L3h.in; fi
[ "$(class $B)" = "$(class $S)" ] || { echo "class still wrong"; exit 1; }
echo "last part: to $E, $((${LAP:-1000000}-$(pts $B))) points"; date
# the long part in pieces of 16,000 frames, every piece saved; every piece knows how many points are still missing, the last jump of all starts at the prescribed place
LX=$(bin/r_cell $S 620B); i=0; f=$B; n=$(($(stat -c %s $f)/2))
while [ ! -f $D/L4.in ]; do i=$((i+1)); o=$D/q$i; m=$((n+16000)); Q=0; [ $((m+8000)) -ge $E ] && { m=$E; Q=128; }
  for s in $(seq $((SD+1)) $((SD+6))); do [ -f $o.in ] && break; env LASTX=$LX PTS=$((${LAP:-1000000}-$(pts $f))) QUIET=$Q $KBA bin/${R}_beam $f $o $m 10 $T $s > $o.log 2>&1; done
  [ -f $o.in ] || { echo "stuck after $f"; exit 1; }
  [ $m = $E ] || { [ -f $o.cut ] || { truncate -s -512 $o.in; touch $o.cut; }; m=$((m-256)); } # the last 256 frames are dropped: so the state handed on is known to live on
  f=$o.in; n=$m; echo "$(date +%H:%M:%S) piece $i to frame $n, $(pts $f) points"; [ $n = $E ] && cp $f $D/L4.in; done
bin/r_awards $D/L4.in $N0; date
for s in $(seq $((SD+1)) $((SD+3))); do PRE=$PRE POOL=${POOL:-8000} CAP=${CAP:-1000} $N bin/${R}_close close $D/L4.in $E $S $D/closed $T $s 40 > $D/meet.log 2>&1 && break; done; tail -n 2 $D/meet.log; date
