#!/bin/bash
# The steps that made the published movie, in their order. Put together afterwards from the scripts and commands that were used; the settings are the original ones.
# usage: whole_game.sh STEP [THREADS]     STEP = 0 to 9, one after the other; start in the folder search after build.sh
# local/tas.in must be there: python3 tools/bk2in.py PUBLISHED.bk2 local/tas.in   (the run by McHazard, TASVideos 4226M; not included)
S=$1; T=${2:-3}; K=local/k; F="nice -n 10 build/realfollow"; mkdir -p $K local/tas; [ -s local/tas/tas.in ] || cp local/tas.in local/tas/tas.in
sz(){ stat -c %s $1; }
part(){ STALE=1 PUB=1 TRIES=48 $F $1 $(sz $K/$2) $K/$2 local/p_$3 60 $T $K/$4; }   # a stretch of the published run hit for hit, with new luck: FIGHT START STRETCH OUT
case $S in
0) # memory after every picture of the published run, and its stretches as lines
  build/snap local/tas/tas.in local/tas/all.ram 63600
  for x in "soda 34237 36170" "bull2 37610 40799" "don2a 42683 43230" "sand 47084 52490" "macho 54775 57316" "tyson 59978 63585"; do set -- $x; build/publine local/tas/tas.in local/tas/all.ram $2 $3 local/p_$1; done ;;
1) # fight 8, Piston Honda II: the punch into the rush at 1:00 (last hit at picture 31,855). Three seeds were run; the second one was used
  nice -n 10 build/rushko2 local/tas/tas.in 30590 400 2 $K/h2.in && build/tail $K/h2.in 40 $K/k0.in && build/menus $K/k0.in $K/m0.in 10@145 10@194 ;;
2) # Soda Popinski, Bald Bull II, Don Flamenco II up to the first knockdown: the published hits
  part 8 m0.in soda soda.in && build/menus $K/soda.in $K/m1.in 10@771 10@820 &&
  part 9 m1.in bull2 bull2.in && build/menus $K/bull2.in $K/m2.in 10@801 30@850 && part 10 m2.in don2a don2a.in ;;
3) # Don Flamenco gets up with 72 health instead of 64: seeds from 2 on, until the later steps could follow
  UPHP=72 UPMAX=531 nice -n 10 build/realbeam 10 42926 $K/don2a.in 1500 60 $T $K/a ${SEED:-2} ;;
4) # second leg, search in the relaxed model: 1,000,000 states a layer, about 3.6 GB
  build/snap $K/a.in $K/a.ram 43494
  KDLIST=1 STEP=10 MACMIN=48 LNUM=12 LEADW=1 FLY=4 EXTRA=2 SV=12 LEAD=100 BEAM=1000000 ALL=$K/a.ram PIC=43494 LINE=$K/k2w nice -n 10 build/bfs 10 828 7000000 $T 80 $K/k2w.kd ;;
5) # the same leg with real buttons and real luck, and the get-up with 40 health
  for i in 0 1 5; do build/cleanline $K/a.ram 43494 $K/k2w.$i $K/c2.$i; UPHP=40 UPMAX=725 SOFT=1 STALE=1 $F 10 43494 $K/a.in $K/c2.$i 400 $T $K/leg2.in; [ -s $K/leg2.in ] && break; done
  build/snap $K/leg2.in $K/leg2.ram 44650 ;;
6) # third leg up to its first hit: lines to every state at clock 876, then with real buttons
  ALL=$K/leg2.ram PIC=44650 WLINE=876 LINE=$K/w3 LNUM=400 STEP=10 MACMIN=48 nice -n 10 build/bfs 10 880 7000000 $T 80 $K/w3.kd
  for i in 0 1 2 3; do build/cleanline $K/leg2.ram 44650 $K/w3.$i $K/cw$i; NOUPS=1 SOFT=1 STALE=1 $F 10 44650 $K/leg2.in $K/cw$i 200 $T $K/w$i.in; [ -s $K/w$i.in ] && break; done
  cp $K/w$i.in $K/w.in; build/snap $K/w.in $K/w.ram $(sz $K/w.in) ;;
7) # third leg from there to the knockdown: no layer cut, with the damage bound (its spacings were seen, not read in the code)
  VB=1 GNN=36 GNS=10 GSS=47 GSN=8 GST=29 KDLIST=1 STEP=10 STAREND=2 TGT=1070 LNUM=40 EXTRA=0 ALL=$K/w.ram PIC=$(sz $K/w.in) LINE=$K/q3a nice -n 10 build/bfs_vb 10 1070 7000000 $T 80 $K/q3a.kd
  build/cleanline $K/w.ram $(sz $K/w.in) $K/q3a.0 $K/cq; SOFT=1 STALE=1 $F 10 $(sz $K/w.in) $K/w.in $K/cq 300 $T $K/don.in ;;
8) # Mr. Sandman, Super Macho Man, Mike Tyson: the published hits
  build/menus $K/don.in $K/m3.in 10@829 30@878 && part 11 m3.in sand sand.in && build/menus $K/sand.in $K/m4.in 10@845 10@1310 &&
  part 12 m4.in macho macho.in && build/menus $K/macho.in $K/m5.in 10@1030 10@1655 10@2035 && part 13 m5.in tyson tyson.in ;;
9) # clocks of all fights, and the buttons as a BizHawk input log
  build/snap $K/tyson.in $K/whole.ram 64100; python3 tools/clocks.py local/tas/all.ram $K/whole.ram; python3 tools/tobk2.py $K/tyson.in "$K/Input Log.txt" ;;
esac
