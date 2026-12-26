#!/bin/bash
# Builds tools/mapper.cpp on a copy of emulator/nes.hpp that counts how the program is mapped, and runs it. usage: tools/mapper.sh ROM MOVIE PICTURES RULE ALIGN PARITY
cd "$(dirname "$0")/.."; EMU=${EMU:-../emulator}; D=.tmp/mapper; mkdir -p $D build; cp $EMU/*.hpp $D/
python3 - $D/nes.hpp <<'E'
import sys
p=sys.argv[1]; s=open(p).read(); a='bank1=(mprg&1)<<14; } else { bank0=(mprg&1)<<14; bank1=0x4000; } }'; assert s.count(a)==1
open(p,'w').write(s.replace(a,a[:-1]+' CALLS++; LAST=PIC; SEEN|=1ull<<(mctl&31); if(bank0!=0||bank1!=0x4000) CROOKED++; }'))
E
g++ -O2 -march=native -w -I $D -o build/mapper tools/mapper.cpp && exec build/mapper "$@"
