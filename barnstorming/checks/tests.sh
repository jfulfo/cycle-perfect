#!/bin/sh
# Tests of the model, not part of the proof. Run check.sh first. About 4 minutes.
cd "$(dirname "$0")/.." || exit 1
R=rom/barnstorming.a26; T=local/tables.bin; B=.lake/build/bin
[ -f $T ] || { echo "run check.sh first"; exit 1; }
lake build machcheck linkcheck modelcheck chipscheck || exit 1
echo "== the function of the theorems, run on both movies from power-on"; $B/machcheck || exit 1
${CC:-cc} -O2 -w -o local/trace tools/tables/trace.c || exit 1
local/trace $R runs/igt912.input runs/short913.input > local/movies.txt; local/trace $R random 74 6 > local/random.txt
echo "== second console in Lean, rules and C emulator"; $B/linkcheck $R $T local/movies.txt local/random.txt || exit 1
echo "== rules and C emulator"; $B/modelcheck $R $T local/movies.txt local/random.txt || exit 1
echo "== the assumption Chips, evaluated at every instruction; undriven bits random"; $B/chipscheck $R noisy-clauses 99 local/movies.txt local/random.txt || exit 1
if [ -d testdata/v1 ]; then lake build cpucheck && python3 -I tools/sst2txt.py testdata/v1 | $B/cpucheck
else echo "SingleStepTests not run: put the folder 6502/v1 of SingleStepTests/65x02 at testdata/v1"; fi
