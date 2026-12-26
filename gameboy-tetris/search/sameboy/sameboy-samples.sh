#!/bin/bash
# sampled starts in SameBoy (aided: divider and picture moved by random amounts at the hand-off), up to where the movie is joined
#   sameboy-samples.sh ROM MOVIE BOOT TIMEDBOOT PLAN N JOBS      (BOOT, TIMEDBOOT and PLAN: see the README)
A="$1 $2 $3 $4 $5 x"; B=$(dirname "$0")/../build/sb/sbany; export B
one(){ RANDOM=$1; d=$(( (RANDOM*32768 + RANDOM) % 16384 * 4 )); l=$(( (RANDOM*32768 + RANDOM) % 17556 * 4 )); o=$(DIVPOKE=$d LCDPOKE=$l JOINONLY=1 $B $2 $1 0 | grep -v Wrote); r=$?
  s=$(echo "$o" | grep -c "difference 0 M-cycles"); j=$(echo "$o" | grep -c ": 0 CPU-visible bytes differ"); [ $s = 1 ] && [ $j = 1 ] && v=ok || v=FAIL
  echo "$v seed $1 divider +$d picture +$l clocks: $(echo "$o" | grep joins)"; }
export -f one; seq 1 $6 | xargs -P $7 -I{} bash -c "one {} '$A'" | sort -k3n
