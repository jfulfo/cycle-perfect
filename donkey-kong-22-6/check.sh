#!/bin/bash
# Builds the theorem from your own ROM files and compares its statement and axioms with what this folder claims.
#   bash check.sh       needs elan, gcc and python3; time and memory: README.md
# All old results are deleted first, so a pass is always a new one.
# HEAVY may name a command that is put in front of the large steps, for example a queue.
# WARNING: afterwards lean/.lake, lean/DK/Seg, lean/DK/Tab and private/ contain bytes of your ROM or tables made from it. Do not share those folders.
set -eo pipefail
cd "$(dirname "$0")"
command -v lake >/dev/null 2>&1 || { echo "lake not found: install elan, which brings the right Lean (https://github.com/leanprover/elan, see README.md)"; exit 1; }
while read -r want f; do
  [ -f "rom/$f" ] || { echo "no ROM: put your own dump at rom/$f (see rom/README.md)"; exit 1; }
  have=$(sha1sum < "rom/$f" | cut -c1-40)
  [ "$have" = "$want" ] || { echo "wrong ROM: SHA-1 of $f is $have, expected $want"; exit 1; }
done < checks/rom.sha1
export DKROM="$PWD/rom" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
rm -rf lean/.lake lean/DK/Seg lean/DK/Tab private bin
mkdir -p private bin

echo "1. a first guess for the ranges of the memory cells, from random play (a hint; Lean checks it)"
gcc -O2 -w -Isrc -o bin/ranges src/ranges.c
./bin/ranges 1200 > private/ranges.txt
echo "2. the certificates of the program parts, made from the ROM and checked by Lean's kernel"
bash tools/lean_segments.sh
echo "3. the table of everything Jumpman can do (a hint; Lean checks it)"
# the table does not exist yet, so `explore` is built without the native library of all modules
(cd lean && sed '/precompileModules/d' lakefile.toml > lakefile_gen.toml && $HEAVY lake -f lakefile_gen.toml build explore; r=$?; rm -f lakefile_gen.toml; exit $r)
(cd lean && $HEAVY ./.lake/build/bin/explore 1000000 ../private/rows.txt | tail -n 1)
python3 -I tools/dist.py private/rows.txt private/dist.txt
python3 -I tools/mktab.py private/dist.txt lean/DK/Tab
(cd lean/DK/Tab && sha256sum -c ../../../checks/table.sha256) || echo "the table is not the one we had; Lean decides"
echo "4. the theorem"
cd lean
$HEAVY lake build Statement
$HEAVY lake env lean ../checks/Report.lean > ../private/Report.txt || { cat ../private/Report.txt; exit 1; }
if grep -rnE "\bsorry\b|^ *axiom " DK Statement.lean --include=*.lean; then echo "FOUND sorry or axiom"; exit 1; fi
if diff ../checks/Report.expected ../private/Report.txt; then echo "OK: Report is as published"; else echo "DIFFERENT from checks/Report.expected"; exit 1; fi
