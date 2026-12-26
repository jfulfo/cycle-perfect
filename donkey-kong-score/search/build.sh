#!/bin/sh
# builds the programs of this folder into bin/; run it in this folder. Needs gcc and g++.
#   m_NAME  the timing of MAME 0.289, with the sound processor
#   f_NAME  fixed wait of 8n+4 clocks for a sprite copy, no sound processor (the model of the Lean proof)
#   r_NAME  the board model with the waits at the video memory (the model of loop/real.cpp)
#   r4_NAME several settings of that model at once, for the studies only
mkdir -p bin work; E=../../tools/search/donkey-kong-emulator; O="-O3 -march=native -fopenmp -fno-strict-aliasing -w -I$E -I../../donkey-kong-22-6/src"
g++ -O2 -std=c++17 -o bin/board board.cpp || exit 1
for p in grow hop_levels steady settle smash trip beam hop close awards cell scan cls absorb steer look phase rel hash; do gcc $O -DFIXED -o bin/f_$p $p.c -lm || exit 1; done
for p in grow hop_levels steady awards rel steer look phase hash; do gcc $O -o bin/m_$p $p.c -lm || exit 1; done
gcc $O -DFIXED -o bin/fhash fhash.c -lm || exit 1
for p in grow settle smash trip beam hop close awards cell scan cls absorb look agree; do gcc $O -DFIXED -DREALW -o bin/r_$p $p.c -lm || exit 1; done
for p in boot; do gcc $O -DFIXED -DREALW -DNSET=4 -fms-extensions -o bin/r4_$p $p.c -lm || exit 1; done
