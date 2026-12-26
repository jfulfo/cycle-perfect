#!/bin/sh
# How much does the movie depend on the assumed power-on state?
# usage: tests/sensitivity.sh ROM MOVIE     (each line: RAM fill, DIV16, clocks to line 0)
cd "$(dirname "$0")/.." || exit 1
run() {
  out=$(build/verify "$1" "$2" "${PASSES:-3}" "$3" "$4" "$5")
  h=$(echo "$out" | sed -n 's/^state after prefix: full \([0-9a-f]*\).*/\1/p')
  echo "ram=$3 div=$4 line0=$5  $h  $(echo "$out" | tail -1)"
}
n=0
for a in "0 ABC8 60" "0xff ABC8 60" "r ABC8 60" "0 ABC0 60" "0 ABC4 60" "0 ABCC 60" "0 ABD0 60" "0 ABD4 60" "0 ABD8 60" \
         "0 ABC8 44" "0 ABC8 48" "0 ABC8 52" "0 ABC8 56" "0 ABC8 64" "0 ABC8 68" "0 ABC8 92" "0 1800 60" "0 ABC8 2000"; do
  set -- "$1" "$2" $a
  run "$1" "$2" "$3" "$4" "$5" &
  n=$((n+1)); [ $((n % 3)) = 0 ] && wait
done
wait
