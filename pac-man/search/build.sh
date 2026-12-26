#!/bin/sh
# build.sh: compiles everything into bin/, the programs for the card into gpu/local/ (these only if NVRTC is set). Start it in this folder.
set -e; E=../../tools/search/pacman-emulator; C=../../tools/search/pacman-gpu; CC="gcc -O3 -march=native -w -I $E"; mkdir -p bin gpu/local
for f in perfect/chain2 src/multi_nc src/extra coins/multi; do $CC -fopenmp -o bin/$(basename $f) $f.c -lm; done; mv bin/multi_nc bin/multi_nc2
for f in perfect/last256 perfect/route21 perfect/repeat perfect/reuse perfect/tstat; do $CC -o bin/$(basename $f) $f.c -lm; done
python3 tools/mk2.py    # src/multigame.c -> src/multigame2.c
for f in build_nc beam70 starts5 clockfit evx near enstat fact bluetime gaingame multigame multigame2 human tol tol2 tol16 digits modelcheck2 expect vfy; do $CC -o bin/$f src/$f.c -lm; done
for f in climb_old aim6 route transplant race check coins2 coins after_event; do $CC -I perfect -o bin/$f coins/$f.c -lm; done
$CC -o bin/hashcmp mame/hashcmp.c
CX="g++ -O3 -march=native -w -I $E -I $C -I gpu/src"; $CC -c -o gpu/local/exact.o $C/exact.c; $CC -c -o gpu/local/start.o gpu/src/start.c
for f in cutin xfer; do $CX -o gpu/local/$f gpu/src/$f.cpp gpu/local/exact.o; done; $CX -o gpu/local/modeltest gpu/src/modeltest.cpp gpu/local/start.o; $CC -o gpu/local/scorerun gpu/src/scorerun.c
if [ -n "$NVRTC" ]; then $CX -I $NVRTC/include -o gpu/local/sweep gpu/src/sweep.cpp gpu/local/exact.o -ldl -lpthread; $CX -I $NVRTC/include -o gpu/local/modelgpu gpu/src/modelgpu.cpp gpu/local/start.o -ldl -lpthread; else echo "NVRTC is not set: gpu/src/sweep.cpp and modelgpu.cpp left out"; fi
