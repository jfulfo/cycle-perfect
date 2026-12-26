#!/bin/sh
# build.sh: compiles everything into bin/, the search for the card as ./dfs6r (only if NVRTC is set). Start it in this folder.
set -e; E=../../tools/search/pacman-emulator; C=../../tools/search/pacman-gpu; CC="gcc -O3 -march=native -w -I $E"; CX="g++ -O3 -march=native -w -I $E -I $C -I src"; mkdir -p bin local
$CC -c -o local/exact.o $C/exact.c; $CC -I src -c -o local/waitev.o src/waitev.c; $CC -c -o local/memoff.o src/memoff.c
for f in mkstarts st60 st60L lastpush randp mkL whole family path after cue lvpts l9score score splice; do $CC -o bin/$f src/$f.c -lm; done
for f in htree hstat htest htol plant follow cpuref cuttest waitwin win chk evt dig2mov begin last; do $CX -o bin/$f -include algorithm src/$f.cpp local/exact.o local/waitev.o local/memoff.o -lpthread; done
if [ -n "$NVRTC" ]; then $CX -I $NVRTC/include -o dfs6r src/dfs6.cpp local/exact.o local/waitev.o -ldl -lpthread; else echo "NVRTC is not set: src/dfs6.cpp left out"; fi
