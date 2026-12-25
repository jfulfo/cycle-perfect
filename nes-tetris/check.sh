#!/bin/sh
# Builds the theorem from your own ROM and compares its statement and axioms with what this folder claims.
# JOBS=n builds n parts at a time. Times and memory: README.md. All old results about the ROM are deleted first, so a pass is always a new one.
# WARNING: afterwards local/ and .lake/ contain bytes of your ROM. Do not share those folders.
cd "$(dirname "$0")" || exit 1
command -v lake >/dev/null 2>&1 || { echo "lake not found: install elan, which brings the right Lean (https://github.com/leanprover/elan, see README.md)"; exit 1; }
for p in g++ python3; do command -v $p >/dev/null 2>&1 || { echo "$p not found: this check needs g++ and python3"; exit 1; }; done
want=3ef4b8d6c668c0de0cfdf508dd28e2ad8de9a2e9
[ -f rom/tetris.nes ] || { echo "no ROM: put your own dump at rom/tetris.nes (see rom/README.md)"; exit 1; }
have=$(tail -c +17 rom/tetris.nes | head -c 32768 | sha1sum | cut -c1-40)
[ "$have" = "$want" ] || { echo "wrong ROM: SHA-1 of the program is $have, expected $want"; exit 1; }
(cd movies && sha256sum -c SHA256SUMS) || exit 1
rm -rf local/Tetris Closed/Tetris .lake/build/lib/lean/Closed/Tetris .lake/build/ir/Closed/Tetris .lake/build/lib/lean/Statement.*
mkdir -p local/Tetris .tmp
gzip -dc movies/nes-tetris-loop.bin.gz > .tmp/movie.bin || exit 1
# Our emulator plays the movie once and writes down the state of the machine at 924 places. These states are only hints: a wrong one makes the check fail.
g++ -O2 -w -I emulator -o .tmp/pack tools/pack.cpp || exit 1
# The last five numbers are the start: RAM filled with 0, align 0, branch rule 1, parity 0, blank flag down.
.tmp/pack rom/tetris.nes .tmp/movie.bin 1677148 55416668 60000 24 local/Tetris 0 0 1 0 0 || exit 1
python3 tools/unpack.py local/Tetris .tmp/movie.bin 55416668 || exit 1
python3 tools/gen.py local/Tetris Tetris $want || exit 1
# Files for the theorem about all starts (check_all_starts.sh). They are made now, because the menu walks lie in the same data folder and Lake would build all parts again if it changed later.
rm -rf .tmp/walks && mkdir .tmp/walks && gzip -dc starts/walks.tar.gz | tar xf - -C .tmp/walks && python3 tools/starts.py Tetris 9 400 starts/states1.txt starts/states2.txt .tmp/walks 22336 32 6 || exit 1
[ "$1" = files ] && exit
set -- Closed/Tetris/Part*.lean
while [ $# -gt 0 ]; do                       # JOBS parts at a time, 1 if not set; none is left out
  g=; n=0; while [ $# -gt 0 ] && [ $n -lt "${JOBS:-1}" ]; do g="$g Closed.Tetris.$(basename "$1" .lean)"; shift; n=$((n + 1)); done
  s=$(date +%s)
  lake build $g > .tmp/build.log 2>&1 || { tail -n 8 .tmp/build.log; echo "$g FAILED: no theorem"; exit 1; }
  echo "$g accepted, $(($(date +%s) - s)) s"
done
lake build Statement || exit 1
lake env lean checks/Report.lean > .tmp/Report.txt || { cat .tmp/Report.txt; exit 1; }
if diff checks/Report.expected .tmp/Report.txt; then echo "OK: Report is as published"
else echo "DIFFERENT from checks/Report.expected"; exit 1; fi
