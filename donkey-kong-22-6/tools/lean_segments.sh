#!/bin/bash
# Generates the certificates of the segments and checks them in the Lean kernel.  Usage: tools/lean_segments.sh [steps per module]
# Needs the user's ROM files (see lean/DK/RomFile.lean) and private/ranges.txt (written by src/ranges.c).
# HEAVY may name a queue for commands that need over 1 GB, e.g. HEAVY="nice -n 10".  Each Lean process has 0.3 to 0.75 GB of
# its own (the 1.3 GB of Lean library that `ps` also shows is shared), so LEAN_NUM_THREADS=6 needs up to 4.5 GB.  gen needs 30 MB, no queue.
set -eo pipefail   # a crash of gen must stop the script
cd "$(dirname "$0")/../lean"; export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-6}; S="H P K1 K3 E1 E2 S F D0 D1 D2 D3 D4 D5 D6 D7 G0 G1 G2 G3 G4 G5 G6 G7 G8 MA MB MC"; X="J J1 R X"
# In a fresh clone the segments do not exist yet, so `gen` is built without the native library of all modules (that is only for DK/Chk)
sed '/precompileModules/d' lakefile.toml > lakefile_gen.toml; $HEAVY lake -f lakefile_gen.toml build gen; rm -f lakefile_gen.toml
./.lake/build/bin/gen 14 $S $X | grep "certificate\|wild\|error" | grep -v " 0 errors"
python3 -I ../tools/mksegs.py ${1:-700} $S -- $X
python3 -I ../tools/mktop.py DK/Top
T=""; for n in $S; do T="$T DK.Seg.$n"; done; for n in $X; do T="$T DK.Seg.${n}c"; done
$HEAVY lake build $T DK.Top.Final
