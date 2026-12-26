#!/bin/bash
# The console movie from 320 random starts with a device that counts latches; 4 threads, 80 starts each. The movie is padded with empty bytes at the end. usage: ROM=your_dump console/starts320.sh OUTDIR  (build/device: run tools/device.sh first)
cd "$(dirname "$0")/.."; O=$1; mkdir -p $O; (gzip -dc ../movies/nes-tetris-console.bin.gz; head -c 6000 /dev/zero) > $O/pad.bin
one(){ i=$1; shift; : > $O/t$i.txt; while [ $# -gt 0 ]; do nice -n 10 build/device ${ROM:?} $O/pad.bin 304500 $2 $((47+i)) $1 0 >> $O/t$i.txt || echo "ended with code $?" >> $O/t$i.txt; shift 2; done; echo finished >> $O/t$i.txt; }
one 0 random 50 FF 24 s128 6 & one 1 random 50 mostly 24 s128 6 & one 2 random 50 s4 24 s128 6 & one 3 random 50 s8 24 s128 6 & wait
