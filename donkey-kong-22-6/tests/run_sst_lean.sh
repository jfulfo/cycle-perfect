#!/bin/bash
# All SingleStepTests/z80 vectors against the processor of the model (lean/DK/Cpu.lean). Put the folder v1 of SingleStepTests/z80 at tests/data/v1. Published result: checks/lean_sst.txt
set -e; cd "$(dirname "$0")/.."
(cd lean && lake build sst) >/dev/null
[ -d tests/data/txt ] || python3 -I tests/sstconv_lean.py tests/data/v1 tests/data/txt
./lean/.lake/build/bin/sst tests/data/txt/*.txt
