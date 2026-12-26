#!/usr/bin/env python3
# The buttons of a BizHawk movie (.bk2) for the NES as an input file (one byte per picture: A 80, B 40, Select 20, Start 10, Up 8, Down 4, Left 2, Right 1).
# The way back is tools/tobk2.py. usage: bk2in.py MOVIE.bk2 OUT
import sys,zipfile
o=bytearray(); L=zipfile.ZipFile(sys.argv[1]).read('Input Log.txt').decode().splitlines(); BIT=[8,4,2,1,0x10,0x20,0x40,0x80]
for l in L:
    if l.startswith('LogKey:') and '#P1 Up|P1 Down|P1 Left|P1 Right|P1 Start|P1 Select|P1 B|P1 A|' not in l: sys.exit('another order of buttons: '+l)
    if l.startswith('|'):
        p=l.split('|'); assert len(p[2])==8 and p[1]=='..',l
        o.append(sum(b for ch,b in zip(p[2],BIT) if ch!='.'))
open(sys.argv[2],'wb').write(o); print(len(o))
