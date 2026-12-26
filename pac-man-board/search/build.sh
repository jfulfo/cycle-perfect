#!/bin/sh
# build.sh: compiles everything beside its source. Start it in this folder.
set -e; E=../../tools/search/pacman-emulator; X=../../pac-man/search/src; CC="gcc -O3 -march=native -w"; CX="g++ -O3 -march=native -w"; mkdir -p logs rob/o rob/r rob/st rob/best rob/f
for f in evl evat cutev evcsv evat3 mg runmv dly chkl lvl ans syn3 one2 l256r rdl ready coal inclk idlecmp mcyc mkst hum2 demo5 demo7 chase scene2 tun3; do $CC -I $E -o fast/$f fast/$f.c -lm; done
$CC -I rob -I $E -fopenmp -o rob/mnc $X/multi_nc.c -lm
$CC -I $E -c -o gate/fast.o gate/fast.c; for f in trace mkload; do $CX -o gate/$f gate/$f.cpp gate/fast.o; done
$CC -I $E -o zex/fast zex/fast.c; $CX -DCORE='"net_flat.h"' -o zex/gate zex/model.cpp
$CX -I chip -o gate/t1 gate/t1.cpp
if [ -n "$PERFECTZ80" ]; then $CC -I $PERFECTZ80 -c -o chip/chip.o chip/chip.c; $CC -c -o chip/sim.o $PERFECTZ80/netlist_sim.c; $CX -I $PERFECTZ80 -o chip/net chip/net.cpp gate/fast.o chip/chip.o chip/sim.o; else echo "PERFECTZ80 is not set: chip/ left out"; fi
