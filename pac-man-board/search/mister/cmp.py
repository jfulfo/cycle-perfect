# cmp.py CORE MINE: M1 cycles of the core against instruction starts of our emulator (prefix fetches of the core are skipped)
import sys
rom=open(sys.argv[3],'rb').read()
A=[];
for l in open(sys.argv[1]):
    a=l.split()
    if a[0] in 'VR': continue
    if a[0]=='I': A[-1]=(A[-1][0],-1); continue
    A.append((int(a[0]),int(a[1],16)))
B=[(int(l.split()[1]),-1) if l[0]=='I' else (int(l.split()[0]),int(l.split()[1],16)) for l in open(sys.argv[2]) if l[0]!='V']
i=j=0; off=None; bad=0; mx=0; last=None; drift={}; n=0; ni=0
while i<len(A) and j<len(B):
    t,p=A[i]; u,q=B[j]
    if p==q or (p==q+1 and rom[q&0x3fff]==0x76):
        o=t-u
        if off is None: off=o; print('offset',o,'first',t,p)
        if o!=off:
            bad+=1
            r=drift; k=(B[j-1][1],o-off); r[k]=r.get(k,0)+1; bad<=6 and print('clock differs at',j,'pc %04X'%(q&0xffff),'by',o-off,'before pc %04X'%(B[j-1][1]&0xffff),'instr start',B[j-1][0]); 
            off=o
        n+=1; ni+=q==-1; last=q; i+=1; j+=1
    elif q<0 and j and p==B[j-1][1]+1: i+=1; hx=hx+1 if 'hx' in globals() else 1 # one HALT fetch more in the core
    elif p<0 and rom[q&0x3fff]==0x76: j+=1 # one more in mine
    else:
        if A[i-1][1]<0 or rom[A[i-1][1]&0x3fff] not in (0xcb,0xed,0xdd,0xfd): print('paths part at',j,'core %04X mine %04X'%(p&0xffff,q&0xffff),'core clock',t); break
        # prefix byte of the core, or HALT fetch
        i+=1; mx+=1
        if mx>200000: break
print('instructions matched',n,'interrupts',ni,'core cycles skipped',mx,'changes of the offset',bad,'left',len(A)-i,len(B)-j)

for k,v in sorted(drift.items(),key=lambda x:-x[1])[:25]: print('  after pc %04X (op %02X %02X): %+d, %d times'%(k[0]&0xffff,rom[k[0]&0x3fff],rom[(k[0]+1)&0x3fff],k[1],v))
