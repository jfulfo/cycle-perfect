#!/bin/bash
# build.sh: compiles everything into this folder, under the names that the scripts use. Start it in this folder.
set -e; E=../../tools/search/pacman-emulator; CX="g++ -O3 -march=native -std=c++20 -fopenmp -fpermissive -w -I $E"; mkdir -p data tmp lv isl p21 q21 i6 ng
$CX -o beam21k src/beam21.cpp; for n in beam21h beam21j; do cp beam21k $n; done; $CX -o beamek src/beame.cpp; cp beamek beamei
$CX -o beam256c src/beam256.cpp; cp beam256c beam256b; $CX -o pgraph src/pgraph.cpp; $CX -o m256 src/m256.cpp
for f in mkstart chk mc3 cmpm pause levels tl splice build chain256 turns256 cut; do gcc -O2 -w -include math.h -I $E -o $f src/$f.c -lm; done; cp chk chk2
