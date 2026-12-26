#!/bin/bash
# Builds tools/device.cpp on a copy of emulator/nes.hpp that counts the latches of the controller port, and runs it. usage: tools/device.sh ROM MOVIE PICTURES RUNS SEED
# The changed copy is made in .tmp/device. EMU: the folder with our emulator. Without arguments it only builds.
cd "$(dirname "$0")/.."; EMU=${EMU:-../emulator}; D=.tmp/device; mkdir -p $D build; cp $EMU/*.hpp $D/
python3 - $D/nes.hpp <<'E'
import sys
p=sys.argv[1]; s=open(p).read(); a='if(a_==0x4016){ apu[0x16]=d; if(strobe&&!(d&1)){'; assert s.count(a)==1
s=s.replace(a,a+' PS++;'); a='struct Nes : Cpu<Nes> {'; assert s.count(a)==1; open(p,'w').write(s.replace(a,'static int PS;\n'+a))
E
g++ -O2 -march=native -w -I $D -o build/device tools/device.cpp && g++ -O2 -march=native -w -I $D -o build/handover console/handover.cpp && { [ $# = 0 ] || exec build/device "$@"; }
