# where the interrupt is taken, relative to the picture edge, and the parity of the clock after LD A,(nn) from RAM
import sys
rom=open('sim/rom.bin','rb').read()
def an(name,ev,base):
    lo=-99;hi=99;par={}
    V=None;prev=None
    for i,(k,t,pc) in enumerate(ev):
        if k=='V': V=t; continue
        if V is None: prev=t; pp=pc; continue
        if k=='I':
            hi=min(hi,t-V) if t-V<200 else hi
        else:
            pass
        if prev is not None and pp is not None and pp>=0 and pp<0x4000 and rom[pp]==0x3a and rom[pp+2]>=0x40 and rom[pp+2]<0x50: par[(t-V)%2]=par.get((t-V)%2,0)+1
        prev=t;pp=pc
    # instructions started after the edge and before the interrupt
    V=None;pend=[]
    for k,t,pc in ev:
        if k=='V': V=t;pend=[]
        elif V is not None and k=='I':
            for x in pend:
                if x-V<200: lo=max(lo,x-V)
            V=None
        elif V is not None: pend.append(t)
    print(name,'interrupt taken for starts at >=',hi,'not for starts at',lo,'parity after RAM reads',par)
def core(f):
    ev=[]
    for l in open(f).read().split('\n')[:-1]:
        a=l.split()
        if a[0]=='R': ev=[]; continue
        if a[0]=='V': ev.append(('V',int(a[1]),0))
        elif a[0]=='I':
            k=ev.pop(); 
            if k[0]=='V': ev.pop(); ev.append(k); ev.append(('I',int(a[1])-1,-1))
            else: ev.append(('I',k[1],-1))
        elif len(a)==2: ev.append(('x',int(a[0]),int(a[1],16)))
    return ev
def mine(f):
    ev=[]
    for l in open(f):
        a=l.split()
        if a[0]=='V': continue
        if a[0]=='I': ev.append(('I',int(a[1]),-1)); t=int(a[1])
        else: t=int(a[0]); ev.append(('x',t,int(a[1],16)))
    out=[];last=None
    for e in ev:
        fr=(e[1]+20)//50688
        if fr!=last: out.append(('V',fr*50688-20,0)); last=fr
        out.append(e)
    return out
for f in sys.argv[1:]:
    an(f+' core',core(f+'/m1.txt'),0)
    try: an(f+' mine (V = edge-20)',mine(f+'/mine.txt'),0)
    except FileNotFoundError: pass
