# coins_out.py IN OUT K: copies a movie without the K-th group of late coins (groups: coin inputs after the start of the game, separated by more than 100 frames; K=0 all); lists the groups
import sys
b=bytearray(open(sys.argv[1],'rb').read()); n=len(b)//2; st=max(i for i in range(n) if b[2*i+1]&0x20); g=[]
for i in range(st+1,n):
    if b[2*i]&0xE0:
        if g and i-g[-1][-1]<100: g[-1].append(i)
        else: g.append([i])
print('late coin groups:',[(x[0],[hex(b[2*i]&0xE0) for i in x]) for x in g]); k=int(sys.argv[3])
for q,x in enumerate(g):
    if k in (0,q+1):
        for i in x: b[2*i]&=0x1f
open(sys.argv[2],'wb').write(b)
