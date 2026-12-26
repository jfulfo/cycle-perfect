#!/bin/sh
# builds the programs of this folder into bin/; run it in this folder. Needs gcc. The emulator is ../../src/dk.h of the repository.
mkdir -p bin work; O="-O3 -march=native -fopenmp -fno-strict-aliasing -w -I../../src"
for p in ${1:-sst boot look difftest difftest2 audit bfs bfs_hash2 bfs_relax rombfs geo levels hammer ifcheck startcheck}; do gcc $O -o bin/$p $p.c -lm || exit 1; done
