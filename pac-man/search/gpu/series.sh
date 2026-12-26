#!/bin/bash
export DIP=${DIP:-CD} # switches of the coin 700 game (5 lives); T depends on them. For older games start with DIP=ED
# levels 9 to 18, joystick free: pieces of at most 60 seconds under the card lock, then at least 3 minutes without it. Stop: touch local/STOP
D=${MOVIES:-movies}; W=${WORK:-work}; Q=$D/nocoin_game/perfect_3333360.mov; F=$D/nocoin/L15_dot70_T50189.mov; mkdir -p local/fam local/st
export FRU=1 PBMIN=2 FREE=960 DMAX=143 TMAX=48 MINT=50620
piece(){ # name, seed, command line; settings in the environment
  [ -f local/STOP ] && exit; [ -n "$UNTIL" ] && [ $(date +%s) -ge $UNTIL ] && { echo "$(date +%H:%M) time is up" >> local/series.txt; exit; }; local n=$1 s=$2; shift 2; SEED=$s flock card.lock timeout 60 nice -n 5 local/sweep "$@" > local/fam/${n}_$s.log 2>&1; local l=local/fam/${n}_$s.log
  echo "$(date +%H:%M) $n $s: $(grep -c '^COVERED.*complete [1-9]' $l) frames with events of $(grep -c '^COVERED' $l), window lines $(grep -c 'WINDOW \*\*\*\|OR BLOCKED' $l), $(grep -o 'best T [0-9]*' $l | sort | tail -1); $(tail -1 $l | cut -c1-150)" >> local/series.txt; sleep ${GAP:-185}; }
start(){ [ -s local/st/$1.bin ] || SAVE=local/st/$1.bin NEED=$2 piece st_$1 $3 $4 - $5 local/fam 400000; }
find_(){ [ -s local/st/$1.bin ] && LOAD=local/st/$1.bin PRE=$1 GO=1500 NGR=1 NFR=3 WORTH=2300 piece $1 $2 $3 - $4 local/fam 400000; }
# level 5 (plays like 7 and 8), start: two ghosts eaten, in step, two second steps; every other piece
E5=$D/starts/L5_e686_two_eaten_bits1100_f1356_1740.mov
five(){ local m=69; [ $(($1%3)) = 0 ] && m=56; [ $(($1%3)) = 1 ] && m=50; DMAX=$m PBMIN=2 FREE=160 GO=1000 NGR=8 NFR=3 WORTH=2430 FMIN=1300 PRE=e686 NEED=0 piece e686 $1 $E5:5 - 1000 local/fam 400000; } # at most 69 dots: before the first fruit
sleep ${1:-0}
E9=$D/starts/L15_e759_two_eaten_bits1100_free1106.mov
e759(){ PBMIN=2 FREE=160 GO=1250 NGR=8 NFR=${2:-3} WORTH=${3:-2430} FMIN=1240 PRE=e759 NEED=0 piece e759 $1 $E9:15 - 1105 local/fam 400000; } # level 15, two ghosts eaten, in step, two second steps, 58 dots
eaten(){ FRU=2 PBMIN=2 FREE=160 GO=1700 NGR=8 NFR=2 WORTH=2430 FMIN=2090 PRE=eat NEED=0 piece eat $1 $E9:15 - 1105 local/fam 400000; } # the first fruit eaten before the event
band(){ local s=$1; shift; DMIN=$1 DMAX=$2 FRU=2 PBMIN=2 FREE=160 GO=1900 NGR=8 NFR=2 WORTH=2430 FMIN=2090 PRE=b$1 NEED=0 piece b$1 $s $E9:15 - 1105 local/fam 400000; } # fruit eaten, least and most dots at the event: 108-114 for level 9, 118-136 for level 15
new(){ local s=$1; shift; DMIN=$1 DMAX=$2 FTM=$3 FRU=3 PBMIN=2 FREE=160 GO=$4 NGR=14 NFR=$5 WORTH=2430 FMIN=$6 PRE=n$1 NEED=0 piece n$1 $s $E9:15 - 1105 local/fam 400000; } # fruit on the screen for at most $3 frames, dots from $1 to $2, about $4 frames of play
GB=$W/five/gB.mov # the five-gain game: search on the very level where the play is needed
unset PBMIN
export FRU=0 NEAR=0 DMIN=0 DMAX=163 # second hit on one level: the fourth energizer after four ghosts at the third; before dot 164 the red ghost has the speed of the others
DH=$W/dh/starts
sv(){ local r; r=$(local/cutin $DH/L13_$1.mov 13 local/st/x.bin | cut -d' ' -f1); FREE=${3:-800} NEED=4 SAVE=local/st/dh_$1_$2.bin piece dh_$1 $2 $DH/L13_$1.mov:13 - $r local/fam ${CAPA:-500000}; }
fi_(){ local r; r=$(local/cutin $DH/L13_$1.mov 13 local/st/x.bin | cut -d' ' -f1); LOAD=local/st/dh_$1_$2.bin PRE=dh GO=${GOO:-1000} NGR=12 NFR=2 WORTH=${WO:-2350} BOT=50676 TOP=50686 MINT=${MI:-50300} REP=600 DMIN=${D0:-110} DMAX=${D1:-163} piece dhf_$1 $3 $DH/L13_$1.mov:13 - $r local/fam 400000; } # events from the saved starts
export GG=$W/sx/gE.mov # the game on whose levels the search runs
E2(){ export BOT=50676 TOP=50686 MINT=${MI:-50630} REP=900 DMIN=${D0:-139} DMAX=${D1:-143} NGR=12 NFR=${NF:-0}; }
fr_(){ local l=$1 k=$2 n=$3 r=$(($3-$4)) s=$5; E2; PRE=d2 FREE=24 GO=$((n-r+14)) WORTH=2400 FMIN=$((n-6)) piece d2f_$l $s $GG:$l local/st/$k.bin $r local/fam 400000; } # second hit on level $1, from the middle of a found play
fl_(){ local l=$1 r; r=$(local/cutin $DH/L13_$2.mov 13 local/st/x$l.bin | cut -d' ' -f1); E2; NFR=${NF:-2} LOAD=local/st/dh_$2_$3.bin PRE=d2 GO=${GOO:-800} WORTH=${WO:-2430} piece d2l_$l $4 $GG:$l local/st/x$l.bin $r local/fam 400000; } # from the saved starts
G14=$D/nocoin_hit/start_level14_after_3_hits_coin700.mov
a14(){ NEED=2 EXA=1 FREE=${3:-760} SAVE=local/st/a14_$1.bin SEED=$1 PBMIN=1 piece a14 $1 $G14:14 local/st/e759.bin ${2:-762} local/fam 500000; } # level 14: exactly two ghosts at the first energizer, back in step
b14(){ BOT=50676 TOP=50686 MINT=${MI:-50600} REP=900 DMIN=67 DMAX=86 FRU=4 FTM=${FT:-180} NEAR=8 TOG=1 NGR=${NG:-14} NFR=${NF:-2} LOAD=local/st/a14_$1.bin PRE=b14 GO=${GOO:-900} WORTH=${WO:-2400} FMIN=${FM:-1200} piece b14 $2 $G14:14 local/st/e759.bin ${3:-762} local/fam 400000; } # first hit there: second energizer, two more ghosts together
b14f(){ local n=$2 r=$(($2-$3)); BOT=50676 TOP=50686 MINT=50655 REP=900 DMIN=67 DMAX=86 FRU=4 FTM=${FT:-180} NEAR=8 TOG=1 NGR=12 NFR=0 PRE=b14 FREE=24 GO=$((n-r+${XT:-14})) WORTH=${WO:-2300} FMIN=$((n-6)) piece b14f $4 $G14:14 local/st/$1.bin $r local/fam 400000; } # the first hit, from the middle of a found play
D14=$D/nocoin_hit/starts_level14
c14(){ local/cutin $D14/L14_$1.mov 14 local/st/c14_$1.bin | cut -d' ' -f1; }
s14(){ local r=$(c14 $1); FRU=0 NEED=4 DMAX=158 FREE=${3:-900} SAVE=local/st/s14_$1_$2.bin piece s14_$1 $2 $D14/L14_$1.mov:14 - $r local/fam 500000; } # third energizer of level 14: all four ghosts, back in step
e14(){ [ "$(stat -c %s local/st/s14_$1_$2.bin 2>/dev/null || echo 0)" -gt 1000 ] || { echo "$(date +%H:%M) e14_$1 $3: SKIPPED, no starts" >> local/series.txt; return; }; local r=$(c14 $1); FRU=0 BOT=50676 TOP=50698 MINT=${MI:-50640} REP=900 DMIN=139 DMAX=158 NGR=${NG:-14} NFR=${NF:-2} LOAD=local/st/s14_$1_$2.bin PRE=e14 GO=${GOO:-900} WORTH=${WO:-2430} piece e14_$1 $3 $D14/L14_$1.mov:14 - $r local/fam 400000; } # second hit there
[ -f local/plan.sh ] && . local/plan.sh
