#!/bin/sh
# builds the programs of this folder into bin/; run it in this folder. Needs gcc. The timing is that of MAME 0.289; SET=-DFIXED sh build.sh takes the simple timing without the sound processor.
mkdir -p bin work; O="-O3 -march=native -fopenmp -fno-strict-aliasing -w $SET -I../before-the-proof -I../../../tools/search/donkey-kong-emulator -I../../src"
for p in ${1:-good good2 maps climb arrive7 robust7 robust7_narrow table rivrun cmp_ram}; do gcc $O -o bin/$p $p.c -lm || exit 1; done
