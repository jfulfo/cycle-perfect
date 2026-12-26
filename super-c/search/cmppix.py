# pixels that differ from the normal credits (BizHawk, by hand), per moment; Mesen's colours are mapped to BizHawk's by majority over all pictures
import sys,glob
import numpy as np
from PIL import Image
T=[2,30,100,200,300,500,700,900,1100,1300,1500,1700,1900,2100,2300,2500,2700,2900,3100,3300,3500,3700,3900,4200]
def L(f):
    a=np.array(Image.open(f).convert('RGB')).astype(np.int64); a=a[:, :, 0]<<16|a[:, :, 1]<<8|a[:, :, 2]
    if a.shape[0]==240: a=a[8:232]
    return a
N=[L(f'shots/cmp_normal_{t:05d}.png') for t in T]
for pat in sys.argv[1:]:
    M=[L(pat%t) for t in T]; mp={}
    if any(m.shape!=N[0].shape for m in M): print(pat,'shape',M[0].shape,N[0].shape); continue
    for a,b in zip(M,N):
        for c in np.unique(a): 
            u,k=np.unique(b[a==c],return_counts=True); d=mp.setdefault(int(c),{}); 
            for x,y in zip(u,k): d[int(x)]=d.get(int(x),0)+int(y)
    best={c:max(d,key=d.get) for c,d in mp.items()}
    print(pat,'different pixels of',N[0].size,[int((np.vectorize(best.get)(a)!=b).sum()) for a,b in zip(M,N)])
