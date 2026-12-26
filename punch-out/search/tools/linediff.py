#!/usr/bin/env python3
# shows a line written by the search (LINE=), picture by picture: chosen bytes. usage: linediff.py LINE from to addr...
import re,sys
src=open('src/key.hpp').read(); body=src[src.index('static void mkkey'):src.index('static void initkey')]
KEY=[]
for m in re.finditer(r'R\(0x([0-9A-Fa-f]+),0x([0-9A-Fa-f]+)\)',body): KEY+=range(int(m[1],16),int(m[2],16)+1)
d=open(sys.argv[1],'rb').read(); n=len(KEY); R=12+n+6; assert len(d)%R==0,(len(d),R)
a=[int(x,16) for x in sys.argv[4:]]
for i in range(int(sys.argv[2]),int(sys.argv[3])+1):
    r=d[(i-1)*R:i*R]; k=dict(zip(KEY,r[12:12+n]))
    print(i,'intent %d luck %s'%(r[0],list(r[2:2+min(r[1],10)])),' '.join('%03X:%02X'%(x,k.get(x,0)) for x in a))
