# lasting game differences: ignores sprites 200-2FF, stack, 1F, 10, pad temporaries; own.ram bh.ram [from]
import sys
a=open(sys.argv[1],'rb').read(); b=open(sys.argv[2],'rb').read(); fr=int(sys.argv[3]) if len(sys.argv)>3 else 5
F=lambda x,i:x[i*2048:i*2048+2048]; n=min(len(a),len(b)+2048)//2048; ig={0x1f,0x10,4,5,0x7f5,0xc,0xd}; run=0
def D(i): A,B=F(a,i),F(b,i-1); return [k for k in range(2048) if A[k]!=B[k] and k not in ig and not 0x100<=k<0x300]
for i in range(fr,n):
    run=run+1 if D(i) else 0
    if run==12: break
else: print('no lasting game difference in',n,'frames'); sys.exit()
k0=i-11; print('game differs from own frame',k0,'of',n)
for i in range(k0-1,k0+5):
    A,B=F(a,i),F(b,i-1); d=D(i); print(i,'1A %02X/%02X room %X/%X cam %02X%02X/%02X%02X st %02X/%02X'%(A[0x1A],B[0x1A],A[0x34],B[0x34],A[0x57],A[0x56],B[0x57],B[0x56],A[0x565],B[0x565]),len(d),['%03X %02X/%02X'%(k,A[k],B[k]) for k in d[:12]], 'sprites',sum(A[k]!=B[k] for k in range(0x200,0x300)))
