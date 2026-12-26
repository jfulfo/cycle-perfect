#!/bin/sh
# Rebuilds every program from source in a clean directory and re-runs every result the report relies on.
# usage: verify_all.sh ROM RECORD.input STELLA.so [WORKDIR]     (about 4 threads, under 3 GB)
# RECORD.input: the earlier published run by another player (its BizHawk input log); it is not in this repository.
# SST: folder 6502/v1 of SingleStepTests/65x02, if you have it. H: the emulator and the fast model, already in this repository.
set -u; cd "$(dirname "$0")"; H=${H:-../tools/tables}
ROM=$1; REC=$2; SO=$3; W=${4:-../local/search}
rm -rf "$W"; mkdir -p "$W/b"; B=$W/b
say(){ echo; echo "== $* [$(date +%H:%M:%S)]"; }
say build
for p in cputest replay modeltest sampletest build coast; do gcc -O3 -march=native -w -I$H -o $B/$p $([ -f $p.c ] && echo $p.c || echo $H/$p.c) || exit 1; done
for p in approach chain bounds check164 first_any tail; do g++ -O3 -march=native -w -I$H -o $B/$p $p.cpp || exit 1; done
for p in stella_check poke3; do gcc -O2 -w -I$H -o $B/$p $p.c -ldl || exit 1; done
sha1sum "$ROM"
say "CPU against SingleStepTests"; [ -d "${SST:-}" ] && python3 -I ../tools/sst2txt.py "$SST" | $B/cputest
say "published run"; $B/replay "$ROM" "$REC" | tail -1
say "collision tables, extracted again from the emulator"; T=$W/tables.bin; $B/modeltest "$ROM" $T 1 100; sha1sum $T
say "every windmill and barn table entry against Stella (one frame each)"; $B/poke3 "$ROM" $T "$SO" 1 2>/dev/null | grep -E "one-frame|table [01]$" > $W/poke3.log & POKE=$!
say "model against emulator, random play"
for s in 2 3 4; do $B/modeltest "$ROM" $T $s 700 > $W/mt$s.log 2>&1 & done; wait; cat $W/mt?.log; echo "-- Stella, table entries:"; cat $W/poke3.log
say "first score: none by t=164 (record rules; phantom goose hits; Up+Down allowed)"
SAMPLE=$W/sa.bin $B/approach "$ROM" $T 164 > $W/a164.log; $B/approach "$ROM" $T 164 0 1 > $W/a164p.log & $B/approach "$ROM" $T 164 1 0 > $W/a164u.log & wait
for f in a164 a164p a164u; do echo "$f: $(grep -c '^score' $W/$f.log) scores; $(grep total $W/$f.log)"; done
say "strongest form: best animation phase assumed, goose slow-downs at any time, Up+Down"; RELAX=1 $B/approach "$ROM" $T 164 1 1 > $W/ph.log; echo "$(grep -c '^score' $W/ph.log) scores; $(grep total $W/ph.log)"
say "same for all nine starting animation phases"
for p in 0 1 2; do for w in 0 1 2; do $B/approach "$ROM" $T 164 0 0 $p $w > $W/a$p$w.log & done; wait; done
for p in 0 1 2; do for w in 0 1 2; do echo "phase $p$w: $(grep -c '^score' $W/a$p$w.log) scores; $(grep total $W/a$p$w.log)"; done; done
say "first score of any kind, relaxed rules (165 is the positive control)"; for t in 164 165; do $B/first_any "$ROM" $T $t; done
say "first score at t=165"; $B/approach "$ROM" $T 165 0 0 0 0 $W/end165.txt $W/wit165.txt > $W/a165.log; grep -E '^score|total' $W/a165.log
say "separate checker (165 is the positive control)"; for t in 163 164 165; do $B/check164 "$ROM" $T $t | tail -1; done
say "nine cycles"; SAMPLE=$W/sc.bin $B/chain "$ROM" $T $W/end165.txt 911 $W/chain911.txt | grep -v '^score'
$B/chain "$ROM" $T $W/end165.txt 910 $W/chain910.txt | grep -v '^score'
$B/chain "$ROM" $T $W/end165.txt 912 $W/chain912.txt | grep -v '^score'
say "bounds that ignore height, and the goose bound"; $B/bounds "$ROM" $T
say "what can still be counted after the last input: buildings 1-11, then a ninth count at t=828.. on the first barn"
$B/tail "$ROM" $T 11 831; echo "one frame more (positive control):"; $B/tail "$ROM" $T 0 832
say "sampled search states, one step in the emulator"; cat $W/sa.bin $W/sc.bin > $W/s.bin
for p in 0 1 2; do $B/sampletest "$ROM" $T $W/s.bin $p 3 > $W/st$p.log & done; wait; cat $W/st?.log
say "movies rebuilt from the search output and replayed from power-on"
sed -n 's/.*start t=165 y=\([0-9]*\) vy=\([0-9]*\) fy=\([0-9]*\) fx=\([0-9]*\) vx=\([0-9]*\) pa=\([0-9]*\).*/\1 \2 \3 \4 \5 \6/p' $W/chain911.txt $W/chain912.txt | sort -u > $W/targets.txt; cat $W/targets.txt
$B/approach "$ROM" $T 165 0 0 0 0 $W/e.txt $W/wit.txt $W/targets.txt > /dev/null
Y1=$(sed -n 's/^F 911 .* y=\([0-9]*\) vy.*/\1/p' $W/chain911.txt); Y2=$(sed -n 's/^F 912 .* y=\([0-9]*\) vy.*/\1/p' $W/chain912.txt)
$B/build "$ROM" $W/wit.txt $W/chain911.txt 911 $Y1 $W/igt912.txt | tail -1; $B/build "$ROM" $W/wit.txt $W/chain912.txt 912 $Y2 $W/short913.txt | tail -1
for m in igt912 short913; do python3 mkbk2.py $W/$m.txt $W/$m x > /dev/null; for x in txt input; do cmp $W/$m.$x ../runs/$m.$x && echo "$m.$x identical to runs/"; done; $B/replay "$ROM" ../runs/$m.input; done
say "Stella, 5 power-ons each"
for f in "$REC" ../runs/igt912.input ../runs/short913.input; do for i in 1 2 3 4 5; do $B/stella_check "$SO" "$ROM" $f 20 2>&1 | grep -E '^Stella: [Fd]|^frames' | tr '\n' ' ' | sed "s|^|$(basename $f): |"; echo; done; done | sort | uniq -c
say done
