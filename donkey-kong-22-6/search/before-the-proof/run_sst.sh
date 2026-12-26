#!/bin/sh
# Runs every SingleStepTests/z80 v1 file against the Z80 core. SST = folder with the .json files
find "$SST" -name '*.json' -print0 | xargs -0 -P3 -n 50 sh -c 'python3 -I sstconv.py "$@" | ./bin/sst' _
