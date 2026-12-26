# cmpm.py BH.ram MES.ram... : first lasting difference (30 frames) between BizHawk's and Mesen's memory; stack and $23 left out, $23 reported alone
import sys,numpy as np
A=np.fromfile(sys.argv[1],np.uint8); A=A.reshape(-1,2056)
off=0 if False else None
def core(x): return x
import struct
hdr=[struct.unpack('<II',A[k,:8].tobytes()) for k in (0,1)]
R=[A[:,8:],A[:,:2048]]
for f in sys.argv[2:]:
    B=np.fromfile(f,np.uint8).reshape(-1,2048); best=None
    for r,Ar in enumerate(R):
        for s in (0,1,2):
            n=min(len(Ar),len(B)-s); D=Ar[:n]!=B[s:s+n]; D[:,0x100:0x200]=False; rnd=D[:,0x23].copy(); D[:,0x23]=False; d=D.any(1); d[:30]=False
            c=int(d.sum()); 
            if best is None or c<best[0]: best=(c,r,s,d,rnd,D,Ar,n)
    c,r,s,d,rnd,D,Ar,n=best; first=None; run=0
    for i in range(n):
        run=run+1 if d[i] else 0
        if run==30: first=i-29; break
    rr=int(np.argmax(rnd[30:]))+30 if rnd[30:].any() else None
    w=[] if first is None else ['%03X=%02X/%02X'%(j,Ar[first,j],B[first+s,j]) for j in np.nonzero(D[first])[0][:10]]
    print(f.split('/')[-1],'rows',n,'layout',r,s,'different',c,'random number first differs',rr,'first lasting',first,w)
