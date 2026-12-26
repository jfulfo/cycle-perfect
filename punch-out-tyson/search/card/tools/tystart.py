# Start states of the next leg out of the ways out after Tyson's knockdowns: python3 -I tools/tystart.py EXITFILE DAMAGE KNOCKDOWNS OUT [CLOCK]
import sys,struct; sys.path.insert(0,'tools'); import tyex
K=tyex.key(); W=(len(K)+8)//8*8; b=open(sys.argv[1],'rb').read(); D=int(sys.argv[2]); kd=int(sys.argv[3]); ck=int(sys.argv[5]) if len(sys.argv)>5 else 0; i=K.index(0x3CA)+1; j=K.index(0x3C9)+1; n=0; S=set()
for o in range(0,len(b),W):
    x=b[o:o+W]
    if x[0]&1==0 or x[i]!=kd or x[j]!=8*kd: continue
    S.add(bytes([D])+x[1:])
with open(sys.argv[4],'wb') as f:
    for x in sorted(S): f.write(struct.pack('<I',ck)+x)
print(len(S),'start states')
