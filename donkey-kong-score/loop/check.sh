#!/bin/bash
# bash check.sh ROMDIR [ROUNDS]    plays both recordings in real.cpp from power-on, then the round ROUNDS times (default 5), and compares the complete state after each
# ROMDIR holds the four program files named in rom.sha1 (US set 1). Needs g++, xz and sha1sum. 5 rounds: about 2.5 minutes for each recording on our PC, one thread.
# CHANGE="FRAME VALUE" in front gives a control: another stick and jump byte in one frame.
# Settings of the model for which the loop was made (see real.cpp); with others Jumpman dies early.
set -eo pipefail
rom=$(cd "$1" && pwd); n=${2:-5}; cd "$(dirname "$0")"
(cd "$rom" && sed 's/ /  /' | sha1sum -c --quiet) < rom.sha1 || { echo "wrong or missing ROM files"; exit 1; }
export PH=${PH:-1175} XW=${XW:-2} NM=${NM:-1} HV=${HV:-304}
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
g++ -O2 -std=c++17 -o "$t/real" real.cpp
r=0
for k in ${LOOPS:-a b}; do
  echo "loop_$k"; xz -dc movies/loop_$k.in.xz > "$t/m"
  # the round is the last 589,824 frames (two bytes each); it is put behind the recording once more
  tail -c 1179648 "$t/m" > "$t/r"; cat "$t/m" "$t/r" > "$t/x"
  "$t/real" "$rom" "$t/x" cycle 1082291 1672115 "$n" || r=1
done
exit $r
