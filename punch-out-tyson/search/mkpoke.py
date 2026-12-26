#!/usr/bin/env python3
"""Another bell for the whole search: random values in every cell that by the tests cannot matter, and exact other values, seen in real games, in the cells that can matter and can differ.
Watched cells: the compared state (src/key.hpp) and the cells read before written in the fight (local/live1.txt from startfree, local/lw.txt from livekey). Which of them can differ at a bell
comes from tools/allbells.cpp (12 bells: password, rematch after a loss, three whole games) and tools/leftover.cpp (what the fight before leaves behind).
A career game does not pass the clearing at $A83F before Tyson; 37 watched cells are then not written between the last fight and the bell. Values here: the bell of the published whole game
(VAL); $328-$32A, 0 in that bell, get another value seen at the end of the fight before. $32B $32C $50D $50E $52D $52E $56D $56E $58A-$58F were 0 in every game (only cleared, or written 0) and stay 0.
Earlier versions were wrong: until 25 December cells were random that are the same at every bell ($BA, $502 ...), then cells were kept that differ in a whole game ($4D0-$4D3, $580-$583).
usage: mkpoke.py SEED OUT [cell=value (hex)]..."""
import re,random,sys
VAL={0x3A:0x03,0x3B:0xB4,0x3C:0x99,0x3D:0x03,0x3B0:0x05,0x4D0:0x87,0x4D1:0x96,0x4D2:0x06,0x4D3:0x02,0x580:0x06,0x581:0x06,0x582:0x01,0x583:0x04,0x585:0xFF,0x586:0xFF,0x587:0xFF,0x588:0x80,0x328:0x13,0x329:0x01,0x32A:0x40,0x410:0x81,0x1F3:0x91}
keep={int(x,16) for x in open('local/live1.txt').read().split()}|set(range(0x1E0,0x200))|set(range(0xD0,0xDC))
for l in open('local/lw.txt'):
    m=re.match(r' ([0-9A-F]{3}): ',l)
    if m: keep.add(int(m[1],16))
for a,b in re.findall(r'R\((0x[0-9A-Fa-f]+),(0x[0-9A-Fa-f]+)\)',open('src/key.hpp').read()): keep|=set(range(int(a,16),int(b,16)+1))
keep-={0x18,0x19,0x1E}
r=random.Random(int(sys.argv[1])); P={a:r.randrange(256) for a in range(2048) if a not in keep}; n=len(P); P.update(VAL)
for x in sys.argv[3:]: a,v=x.split('='); P[int(a,16)]=int(v,16)
open(sys.argv[2],'w').write(''.join('%03X %02X\n'%q for q in sorted(P.items()))); print('cells with random values',n,', with exact other values',len(VAL),', as at our bell',2048-len(P))
