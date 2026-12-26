"""The fight search once more over its finished lists, by other code: is every way to an end at frame T or earlier excluded, with every list that is needed present and long enough?
usage: fightcheck.py RUNBASE T [SETBASE]   (without SETBASE: the old runs, whose set is only the known states). Env SHORT=n: control, every wait before 1:30 made n frames shorter."""
import sys,struct,os,re,glob,functools,collections
B=sys.argv[1]; T=int(sys.argv[2]); SET=sys.argv[3] if len(sys.argv)>3 else None; SH=int(os.environ.get('SHORT','0')); EV=1810; BIG=10**9
K=[]; [K.extend(range(int(a,16),int(b,16)+1)) for a,b in re.findall(r'R\((0x[0-9A-Fa-f]+),(0x[0-9A-Fa-f]+)\)',open('src/key.hpp').read())]; KN=len(K); K1=KN+1; K3=KN+3
cl={}; rep={}; mem=collections.defaultdict(list); d=open(B+'.m','rb').read(); w=K3+24
for i in range(0,len(d),w):
    k=d[i:i+K1]
    if k not in cl: r=rep.setdefault(d[i+K3:i+w],k); cl[k]=r; mem[r].append(k)
C=lambda y: cl.get(y,y)
xr={}; xs={}
if os.path.exists(B+'.mx'):
    d=open(B+'.mx','rb').read()
    for i in range(0,len(d),w): k=d[i:i+K3]; xr.setdefault(k,xs.setdefault(d[i+K1:i+w],k))
def rd(pat):
    E={}
    for f in sorted(glob.glob(pat)):
        d=open(f,'rb').read(); p=0
        while p+K3+20<=len(d):
            k=d[p:p+K3]; _,cut,n=struct.unpack_from('<3i',d,p+K3); p+=K3+20; e=p+n*(8+K1)
            if e>len(d): break
            if k not in E or E[k][0]<cut-1:
                L=set(); F=set()
                while p<e:
                    dt,dm=struct.unpack_from('<2i',d,p); y=d[p+8:p+8+K1]; p+=8+K1
                    if dt<=cut-1: (F.add((dt,y[0])) if dm<0 else L.add((dt,dm,C(y))))
                E[k]=(cut-1,L,F)
            p=e
    return E
def files(x): return [f for f in glob.glob(B+x+'*') if re.fullmatch(re.escape(B+x)+r'(\.\d+)?',f)]
def rdall(x):
    E={}
    for f in files(x):
        for k,v in rd(f).items():
            if k not in E or E[k][0]<v[0]: E[k]=v
    return E
def norm(E): # lists under the first member of the class
    O={}
    for k,v in E.items():
        r=C(k[:K1])+k[K1:]
        if r not in O or O[r][0]<v[0]: O[r]=v
    return O
Q=rdall('.p')
for k,v in rdall('.start').items():
    if k not in Q or Q[k][0]<v[0]: Q[k]=v
P=norm(Q); A=norm(rdall('.a')); X=rdall('.x'); ST=next(iter(rd(B+'.start')))[:K1]; INV=b'\xff\xff'
RS={(0,0):set(),(0,1):set(),(1,0):set(),(1,1):set()}; d=open((SET or B)+'.rs','rb').read()
for i in range(0,len(d),KN+4): RS[d[i],d[i+1]].add(C(d[i:i+1]+d[i+2:i+2+KN]))
if SET: d=open(SET+'.hit','rb').read(); ALL={C(d[i:i+K1]) for i in range(0,len(d),K1)}
else: ALL=set(cl.values())
ALL|={C(ST)}|set().union(*RS.values()); nol=[k for k in ALL if k+INV not in P]; print('states of the set, by class: %d; without a list: %d; lists: %d first arrivals, %d all, %d across 1:30'%(len(ALL),len(nol),len(P),len(A),len(X)))
out={y for E in (P,A,X) for v in E.values() for _,_,y in v[1]}-ALL; print('states in lists that are not in the set: %d; damages %s'%(len(out),sorted({x[1] for E in (P,A,X) for v in E.values() for x in v[1]})))
def table(ph):
    S=[k for k in ALL if k[0]==ph]; L={k:(P[k+INV][0]-(SH if not ph else 0),[(dt-(SH if not ph else 0),dm,y) for dt,dm,y in P[k+INV][1]],min((dt for dt,_ in P[k+INV][2]),default=BIG)) for k in S}; H=[dict.fromkeys(S,0)]; U=[0]
    for D in range(1,97):
        q=U[max(0,D-5)]; x={k:min([c+1+q]+[dt+H[max(0,D-dm)][y] for dt,dm,y in l]) for k,(c,l,f) in L.items()}; r=min(x[y] for y in RS[ph,1])
        while True:    # Mac falls (no clock time), then any state after a count
            z={k:min(x[k],L[k][2]+r) for k in x}; r2=min(z[y] for y in RS[ph,1]); done=z==x; x,r=z,r2
            if done: break
        H.append(x); U.append(min(x.values()))
    return H,U
H0,U0=table(0); H1,U1=table(1); V0=[min(h[y] for y in RS[0,0]) for h in H0]; V1=[min(h[y] for y in RS[1,0]) for h in H1]; N=[96,56,40]
print('least frames before 1:30: 96 from the bell %d, 56 up %d, 40 up %d; after 1:30, 40 up %d; best state, 40 points: %d and %d'%(H0[96][C(ST)],V0[56],V0[40],V1[40],U0[40],U1[40]))
@functools.lru_cache(None)
def low(t,D,kd,k):   # no end before this; k: state, 'any' hit state, 'up' after a fall of Tyson
    rest=sum(V1[n] for n in N[kd+1:])
    if t>=EV: return t+U1[D]+rest
    g=(lambda d:H0[d][k]) if isinstance(k,bytes) else (lambda d:U0[d]) if k=='any' else (lambda d:V0[d]); b=BIG
    for d in range(D):
        if t+g(d)<=EV: b=min(b,EV+U1[max(0,D-d-5)]+rest)
    f=t+g(D)
    if f<=EV: b=min(b,f if kd==2 else low(f,N[kd+1],kd+1,'up'))
    return b
def LB(t,k,D,kd):
    if D<=0: return t if kd==2 else (low(t,N[kd+1],kd+1,'up') if not k[0] else t+V1[N[kd+1]]+sum(V1[n] for n in N[kd+2:]))
    return t+H1[D][k]+sum(V1[n] for n in N[kd+1:]) if k[0] else low(t,D,kd,k)
def late(t,c,k,D,kd):
    c+=t+1; r=sum(V1[n] for n in N[kd+1:])
    if k[0] or c>=EV: return c+U1[max(0,D-5)]+r
    return low(c,D-5,kd,'any') if D>5 else c if kd==2 else low(c,N[kd+1],kd+1,'up')
if os.environ.get('TABLES'):
    F=collections.Counter()
    for k in ALL: c=P[k+INV][0]; F[k[0],c//20*20]+=1
    print('ends of the lists (phase, frames):',sorted(F.items())); print('best state, before:',[(d,U0[d]) for d in (5,10,15,20,40,56,96)],'after:',[(d,U1[d]) for d in (5,10,15,20,40,56,96)]); print('no end before, from the bell:',low(3,96,0,C(ST))); sys.exit()
seen=set(); todo=[(3,C(ST),96,0)]; miss=collections.Counter(); opn=collections.Counter(); least=BIG; ends=[]
def go(t,k,D,kd):
    global least
    s=(t,k,max(0,D),kd)
    if s in seen: return
    b=LB(*s)
    if b>T: least=min(least,b); return
    seen.add(s); todo.append(s)
while todo:
    t,k,D,kd=todo.pop()
    if D==0:
        if kd==2: ends.append(t); continue
        for y in RS[k[0],0]: go(t,y,N[kd+1],kd+1)
        continue
    use=[]
    if k[0]: use=[(P.get(k+INV),0,BIG)]
    else:
        a=A.get(k+INV); use=[(a,0,EV)]
        if a and t+a[0]>=EV:
            q=EV-t; z=struct.pack('<H',q); use+= [(X.get(k+z),EV,BIG)] if q>30 else [(X.get(xr.get(m+z)),EV,BIG) for m in mem.get(k,[k])]
    for i,(e,lo,hi) in enumerate(use):
        if e is None: miss['after' if k[0] else 'across' if lo else 'before']+=1; continue
        c,L,F=e; s=0 if k[0] else SH
        for dt,dm,y in L:
            if lo<=t+dt<hi: go(t+dt-s,y,D-dm,kd)
        for dt,ph in F:
            if lo<=t+dt<hi:
                for y in RS[ph,1]: go(t+dt-s,y,D,kd)
        if i==0 and not k[0] and t+c>=EV: continue
        b=late(t,c-s,k,D,kd)
        if b<=T: opn[k[0],c]+=1
        else: least=min(least,b)
print('situations looked at: %d; ends at or before %d: %s; lists missing: %s; lists too short: %s; least bound among everything cut off: %s'%(len(seen),T,sorted(set(ends))[:5] or 'none',dict(miss) or 'none',dict(opn) or 'none',least))
print('RESULT:','NO END by frame %d'%T if not(ends or miss or opn or out or nol) else 'not shown')
