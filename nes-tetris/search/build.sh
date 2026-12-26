#!/bin/bash
# Builds the search and the tests into build/. usage: ./build.sh [ROM]     with your own dump also the fast core and the programs that use it
# EMU: the folder with our emulator (cpu.hpp, flat.hpp, nes.hpp), already in this repository. Give full paths.
cd "$(dirname "$0")" || exit 1; mkdir -p build .tmp; EMU=${EMU:-../emulator}; F="g++ -O2 -march=native -w -pthread -I $EMU -I src"; bad=0
b(){ $F $3 -o build/$1 $2 || { echo "FAILED: $1"; bad=1; }; }
for t in play1 knobs genfast run replay rewind retarget inv2 predict predict_corrected turns verify pverify states scan scan4 facts ramhash walkcheck allstarts phases merge align power2 warm crashpair shift nmitrace pieces nhcuts nhkeys nhregs nhpc; do b $t tools/$t.cpp; done
b sst tests/sst.cpp
if [ -n "$1" ]; then build/genfast "$1" build/fast.inc ${MOVIE:+"$MOVIE" 20000} || exit 1     # MOVIE: buttons, one byte per picture
  for t in moment fasttest; do b $t tools/$t.cpp "-I build"; done; for t in run states scan4; do b $t tools/$t.cpp "-DFAST -I build"; done
  python3 console/mkshort.py && b short console/short.cpp "-DFAST -I build"; fi
exit $bad
