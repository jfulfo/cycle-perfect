#!/usr/bin/env python3
"""The whole fight in the relaxed model: is there any end at clock frame T or earlier?
Situations: (arrival frame, hit state, damage still needed, knockdowns so far). Lists of next hits come from build/edges, complete up to `cut` frames:
  min lists: first arrival at each state (used after 1:30, where nothing depends on the clock any more, and for lower estimates),
  all lists: every arrival frame (used before 1:30), crossing lists: made for the exact arrival frame, across 1:30 (frame 1810).
Knockdowns of both fighters go through build/count3 (complete search of the count). A hit later than `cut` is not in the lists: if it could still lead to an
end by T (least remaining time from ANY known hit state), the situation is reported as OPEN and gets lists with a larger margin.
States are merged (tools/merge.py): SETF=30 build/edges4 gives for each state the sums over its hits up to frame 30 and over the set of states at frame 30; equal sums mean the
same future. Of each class only the first state gets lists. Not justified, and not done, when 1:30 falls into those 30 frames: there every
member gets its own sums, made with 1:30 at its true place, and only members with the same distance to 1:30 and the same sums are merged.
The set of hit states is COMPLETE before the search starts: tools/closall.sh writes ALLBASE.hit (every hit state, whatever the wait), ALLBASE.kd (all falls) and ALLBASE.rs (all
states after a count). So "the best of all hit states" is a true bound for every later hit and every later fall. If a list ever leads to a hit state that is not in
that set, the set was not complete: ALARM, no result. Falls found here with another picture of the clock ($302-$30E: the set was made with the clock held) go through the
count search as well; if that gives a state that is not in the set: ALARM.
usage: fight3.py OUTBASE T MARGIN THREADS ALLBASE      (OUTF=folder: also writes states, classes and bounds for the independent check, see tools/export.sh)"""
import sys,struct,subprocess,os,re,collections
import numpy as np
O,T,M,TH,ALL=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],sys.argv[5]
K=[]; [K.extend(range(int(a,16),int(b,16)+1)) for a,b in re.findall(r'R\((0x[0-9A-Fa-f]+),(0x[0-9A-Fa-f]+)\)',open('src/key.hpp').read())]
KN=len(K); K1=KN+1; K3=KN+3; INV=b'\xff\xff'; EV=1810; NEED=[96,56,40]; STAY=os.environ.get('STAY','1')=='1'; I={}; BIG=10**9
def load(f):
    E={}
    if not os.path.exists(f): return E
    d=open(f,'rb').read(); p=0
    while p+K3+20<=len(d):
        k=d[p:p+K3]; first,cut,n=struct.unpack_from('<3i',d,p+K3); p+=K3+20
        if p+n*(8+K1)>len(d): break
        L=[]; md=set()
        for i in range(n):
            dt,dm=struct.unpack_from('<2i',d,p); y=d[p+8:p+8+K1]; p+=8+K1
            if dm>0: L.append((dt,dm,I.setdefault(y,y)))
            else: md.add((dt,y[0]))
        if k not in E or E[k][0]<cut-1: E[k]=(cut-1,L,sorted(md))
    return E
def upd(E,F):                      # the longer list wins
    for k,v in F.items():
        if k not in E or E[k][0]<v[0]: E[k]=v
def alarms():                      # tools/edges.cpp reports only things that must not happen: any of them ends the search
    al={l.strip().split(':')[0] for l in open(O+'.elog') if 'special' in l}
    if al: sys.exit('ALARM in the lists, no result: %s'%sorted(al))
def make(E,want,name,f,mind,margin=M):
    want=list(want)
    if not want: return E
    open(O+'.want','wb').write(b''.join(want)); env=dict(os.environ,KDFILE=O+'.kd'); env.pop('MINDT',None)
    if mind: env['MINDT']='1'
    if margin!=M: f+='.%d'%margin
    print('  %s: %d lists'%(name,len(want)),flush=True); subprocess.run(['build/edges4','local/in1.bin','600',TH,str(margin),O+'.want',f],env=env,check=True,stdout=open(O+'.elog','a')); upd(E,load(f)); alarms(); return E
if not os.path.exists(O+'.kd'):
    for x in ('kd','rs','kn'): open(O+'.'+x,'wb').write(open(ALL+'.'+x,'rb').read())
KDSIZE=os.path.getsize(ALL+'.kd'); assert int(open(ALL+'.kn').read())==KDSIZE
if not os.path.exists(O+'.start'): subprocess.run(['build/edges4','local/in1.bin','600','1',str(M),'START',O+'.start'],env=dict(os.environ,MINDT='1',KDFILE=O+'.kd'),check=True,stdout=open(O+'.elog','a'))
START=next(iter(load(O+'.start')))[:K1]; P=load(O+'.p'); P.update(load(O+'.start')); A=load(O+'.a'); X=load(O+'.x')
for mm in (30,60,120,240): upd(P,load(O+'.p.%d'%mm)); upd(A,load(O+'.a.%d'%mm)); upd(X,load(O+'.x.%d'%mm))
RT={0:[],1:[]}; RM={0:[],1:[]}; ksize=0; N=set()
CLS={}; SUM={}; MEM={}; MF=30; mpos=0
def readm():                       # classes: the first state with these sums stands for all
    global mpos
    if not os.path.exists(O+'.m'): return
    d=open(O+'.m','rb').read(); w=K3+24
    while mpos+w<=len(d):
        k=d[mpos:mpos+K1]; q=d[mpos+K3:mpos+w]; mpos+=w; k=I.setdefault(k,k)
        if k in CLS: continue
        r=SUM.setdefault(q,k) if q[16:24]!=bytes(8) else k; CLS[k]=r;   # an empty set of states says nothing: never merged
        MEM.setdefault(r,[]).append(k)
def remap():
    global N,START
    for E in (P,A,X):
        for key in list(E):
            k=key[:K1]; r=CLS.get(k,k); c,L,md=E[key]
            if E is X and struct.unpack('<H',key[K1:])[0]<=MF: r=k
            E[key]=(c,list({(a,b,CLS.get(y,y)) for a,b,y in L}),md)
            if r!=k:
                z=r+key[K1:]
                if z not in E or E[z][0]<c: E[z]=E[key]
                del E[key]
    for R in (RT,RM):
        for ph in (0,1): R[ph]=list({CLS.get(y,y) for y in R[ph]})
    N={CLS.get(k,k) for k in N}; START=CLS.get(START,START)
XC={}; SUMX={}; xpos=0
def readx():
    global xpos
    if not os.path.exists(O+'.mx'): return
    d=open(O+'.mx','rb').read(); w=K3+24
    while xpos+w<=len(d):
        k=d[xpos:xpos+K3]; q=d[xpos+K1:xpos+w]; xpos+=w      # q: distance to 1:30 and the sums
        if k not in XC: XC[k]=SUMX.setdefault(q,k) if q[18:26]!=bytes(8) else k
def mergex(S):
    S=sorted(S); open(O+'.mw','wb').write(b''.join(S)); subprocess.run(['build/edges4','local/in1.bin','600',TH,str(M),O+'.mw',O+'.mo'],env=dict(os.environ,KDFILE=O+'.kd',SETF=str(MF)),check=True,stdout=open(O+'.elog','a'))
    alarms(); d=open(O+'.mo','rb').read(); assert len(d)==len(S)*(K3+24); open(O+'.mx','ab').write(d); readx(); print('  merged near 1:30: %d new, now %d states with their distance in %d classes'%(len(S),len(XC),len(SUMX)),flush=True)
def merge(S):
    S=[k for k in S if k not in CLS]
    if not S: return False
    open(O+'.mw','wb').write(b''.join(k+INV for k in S)); subprocess.run(['build/edges4','local/in1.bin','600',TH,str(M),O+'.mw',O+'.mo'],env=dict(os.environ,KDFILE=O+'.kd',SETF=str(MF)),check=True,stdout=open(O+'.elog','a'))
    alarms(); d=open(O+'.mo','rb').read(); assert len(d)==len(S)*(K3+24); open(O+'.m','ab').write(d); readm(); remap(); print('  merged: %d new states, now %d states in %d classes'%(len(S),len(CLS),len(MEM)),flush=True); return True
def counts():                      # resume states after knockdowns; only the new knockdown states are searched, the results are kept in OUTBASE.rs
    global ksize
    s=os.path.getsize(O+'.kd')
    if s==ksize: return False
    done=int(open(O+'.kn').read()) if os.path.exists(O+'.kn') else 0
    if s>done:
        d=open(O+'.kd','rb').read()[done:]; R=[d[i:i+2051] for i in range(0,len(d),2051)]; out=b''
        for full,sel in (('1',R),):
            if not sel: continue
            open(O+'.kdnew','wb').write(b''.join(sel)); r=subprocess.run(['build/count4','local/in1.bin',O+'.kdnew',TH,O+'.res',full,'200000000'],capture_output=True,text=True,check=True).stdout; open(O+'.clog','a').write(r)
            if 'COMPLETE:' not in r or 'NOT COMPLETE' in r: sys.exit('count search not complete')
            bad=[x for x in re.findall(r'special (\d+)',r) if x!='253']     # 253: Mac counted out, the fight is lost
            if bad: sys.exit('ALARM in the count, no result: special %s'%bad)
            out+=open(O+'.res','rb').read()
        open(O+'.rs','ab').write(out); open(O+'.kn','w').write(str(s))
    ksize=s; new=0; hp=collections.Counter(); d=open(O+'.rs','rb').read(); w=KN+4
    for i in range(0,len(d),w):
        ph,who=d[i],d[i+1]; y=bytes([ph])+d[i+2:i+2+KN]; y=I.setdefault(y,y); L=(RM if who else RT)[ph]; hp['phase %d %s'%(ph,'Mac down' if who else 'Tyson up with %d'%d[i+2+KN])]+=1
        if (who,y) not in FULLRS: sys.exit('ALARM: a state after a count that is not in the complete set, no result')
        if y not in SEEN[who]: SEEN[who].add(y); L.append(y); new+=1
    print('  counts: %d knockdown states; resume states: %d %d after Tyson down, %d %d after Mac down %s'%(s//2051,len(RT[0]),len(RT[1]),len(RM[0]),len(RM[1]),dict(hp)),flush=True)
    return new>0
SEEN=(set(),set()); TRIED=set(); FULLRS=(lambda d,w: {(d[i+1],bytes([d[i]])+d[i+2:i+2+KN]) for i in range(0,len(d),w)})(open(ALL+'.rs','rb').read(),KN+4)
def close():                       # all hit states reachable within the margin, both phases (phase 1 from the crossing lists)
    global N
    while True:
        if merge(N): continue
        q=[k for k in N if k+INV not in P]
        if q: make(P,[k+INV for k in q],'classes',O+'.p',True); remap()
        q=[k+INV for k in N if P[k+INV][0]<60 and P[k+INV][1] and P[k+INV][0]-60<min(e[0] for e in P[k+INV][1])-1]    # lists that end early: longer ones, so that the bound for later hits is sharp (only a matter of speed)
        if q: make(P,q,'classes, long',O+'.p',True,60); remap()
        n={y for k in N for _,_,y in P[k+INV][1]}|{y for v in X.values() for _,_,y in v[1]}|{y for v in A.values() for _,_,y in v[1]}
        n={CLS.get(y,y) for y in n}
        if not (n<=N): sys.exit('ALARM: %d hit states that are not in the complete set, no result'%len(n-N))
        if counts(): N|=set(RT[0]+RT[1]+RM[0]+RM[1]); remap(); continue
        return
def hvalues():                     # H[ph][d][k]: least frames from k to d more damage in one phase; hits and falls beyond the cut are bounded by the best state of all
    H={}; loose={}                 # loose: states whose bound, not a listed hit, decides a least value: they get longer lists
    for ph in (0,1):
        S=sorted(k for k in N if k[0]==ph); ix={k:i for i,k in enumerate(S)}; n=len(S)
        if not n: H[ph]=([{} for _ in range(97)],[BIG]*97); continue
        cut=np.array([P[k+INV][0] for k in S],dtype=np.int64); a=np.array([(i,dt,dm,ix[y]) for i,k in enumerate(S) for dt,dm,y in P[k+INV][1]],dtype=np.int64).reshape(-1,4)
        m=np.full(n,BIG,dtype=np.int64)     # first possible fall of Mac
        for i,k in enumerate(S):
            for dt,_ in P[k+INV][2]: m[i]=min(m[i],dt)
        R=np.array([ix[y] for y in RM[ph]],dtype=np.int64); h=np.zeros((97,n),dtype=np.int64); u=[0]
        for d in range(1,97):
            x=cut+1+u[max(0,d-5)]
            if len(a): np.minimum.at(x,a[:,0],a[:,1]+h[np.maximum(0,d-a[:,2]),a[:,3]])
            while len(R):          # Mac's knockdown costs no clock time
                y=np.minimum(x,m+x[R].min())
                if (y==x).all(): break
                x=y
            h[d]=x; u.append(int(x.min()))
        # follow the fastest lines from the best states, from the states after counts and from the bell to the place where the bound takes over
        o=np.argsort(a[:,0],kind='stable'); a=a[o]; at=np.searchsorted(a[:,0],np.arange(n+1)); from_=[ix[k] for k in ([START] if START in ix else [])+RT[ph]+RM[ph]]
        for D in range(1,97):
            if D%5>1: continue
            for i in set(np.flatnonzero(h[D]==u[D])[:50])|set(from_):
                d=D
                while d>0:
                    v=h[d][i]; z=a[at[i]:at[i+1]]; f=np.flatnonzero(z[:,1]+h[np.maximum(0,d-z[:,2]),z[:,3]]==v)
                    if len(f): d-=int(z[f[0],2]); i=z[f[0],3]; continue
                    if len(R) and m[i]+h[d][R].min()==v: i=R[int(h[d][R].argmin())]; continue
                    k=S[i]
                    if k+INV not in loose:
                        c,L,_=P[k+INV]; f=min((e[0] for e in L),default=c-M); mm=next((q for q in (60,120,240) if q>c+1-f and (k,q) not in TRIED),None)
                        if mm: loose[k+INV]=mm; TRIED.add((k,mm))
                    break
        H[ph]=([dict(zip(S,map(int,q))) for q in h],u)
    return H,loose
readm(); readx(); remap(); rnd=0
d=open(ALL+'.hit','rb').read(); assert len(d)%K1==0; N={START}|{I.setdefault(d[i:i+K1],d[i:i+K1]) for i in range(0,len(d),K1)}; n0=len(N)-1; counts(); N|=set(RT[0]+RT[1]+RM[0]+RM[1]); open_all=set(N); print('complete set: %d hit states, %d with the states after counts and the start'%(n0,len(N)),flush=True); remap()
margins=collections.defaultdict(lambda: M)
while True:
    while True:
        close(); H,loose=hvalues()
        if not loose: break
        for mm in (60,120,240): make(P,[k for k,m in loose.items() if m==mm],'where the bound decides, margin %d'%mm,O+'.p',True,mm)
        remap()
    h0,u0=H[0]; h1,u1=H[1]
    r0=[min((h[y] for y in RT[0]),default=0) for h in h0]; r1=[min((h[y] for y in RT[1]),default=0) for h in h1] if RT[1] else ([0]*97 if not h1[0] else u1)
    if not h1[0]: u1=[0 if d<=0 else 20+85*((d+4)//5-1) for d in range(97)]; r1=u1      # first guess, replaced as soon as states after 1:30 are known
    memo={}
    def end(t,D,kd,G,key):         # earliest end of the fight from here, before 1:30 with the values before it; the first hit after 1810 may come at once
        q=(t,D,kd,key); b=memo.get(q)
        if b is not None: return b
        rest=sum(r1[n] for n in NEED[kd+1:]); b=BIG
        if t>=EV: b=t+u1[D]+rest
        else:
            for d in range(0,D):
                if t+G(d)<=EV: b=min(b,EV+u1[max(0,D-d-5)]+rest)
            g=t+G(D)
            if g<=EV: b=min(b,end(g,NEED[kd+1],kd+1,lambda d:r0[d],None) if kd<2 else g)
        memo[q]=b; return b
    def rem(t,k,D,kd):
        if k[0]: return t+(h1[D][k] if k in h1[0] else u1[D])+sum(r1[n] for n in NEED[kd+1:])
        return end(t,D,kd,(lambda d:h0[d][k]) if k in h0[0] else (lambda d:u0[d]),k)
    mono=0
    for kd in (0,1,2):                 # a later start of the same rest never has a smaller bound: needed because Tyson may fall later than the first time the damage is enough
        for D in range(1,97):
            for G,key in ((lambda d:r0[d],'mr'),(lambda d:u0[d],'mu')):
                v=[end(t,D,kd,G,key) for t in range(3,T+2)]
                if any(b<a for a,b in zip(v,v[1:])): sys.exit('ALARM: the lower bound falls with a later start, no result: kd %d D %d'%(kd,D))
                mono+=len(v)
    print('  lower bounds grow with the time: %d values looked at'%mono,flush=True); memo.clear()
    if os.environ.get('MONO')=='all' and h1[0]:  # the same for EVERY state before 1:30, damage, number of falls and frame (own formula, compared with end() at random places). MONOCTL=1: control, one later value made smaller, must be found
        import random
        U1=np.array(u1,dtype=np.int64); S0=sorted(h0[0]); GG=np.array([[h[k] for h in h0] for k in S0],dtype=np.int64); assert (np.diff(U1)>=0).all() and (np.diff(GG,axis=1)>=0).all(); tt=np.arange(3,T+2); seen=0; bad=0; cmpn=0; rg=random.Random(5)
        for kd in (0,1,2):
            rest=sum(r1[n] for n in NEED[kd+1:]); nx=np.array([BIG]*3+[end(g,NEED[kd+1],kd+1,lambda d:r0[d],None) if kd<2 else g for g in range(3,EV+1)],dtype=np.int64)
            if os.environ.get('MONOCTL') and kd==1: nx[1700]-=40
            for c0 in range(0,len(S0),400):
                Z=GG[c0:c0+400]; dm=np.stack([np.searchsorted(z,EV-tt,side='right')-1 for z in Z])       # largest damage that fits before 1:30
                for D in range(1,97):
                    v=EV+rest+U1[np.maximum(0,D-np.minimum(D-1,np.maximum(dm,0))-5)]; g=tt[None,:]+Z[:,D:D+1]; v=np.where(g<=EV,np.minimum(v,nx[np.minimum(g,EV)]),v); v=np.where(tt[None,:]>=EV,tt[None,:]+u1[D]+rest,v)
                    b=int((np.diff(v,axis=1)<0).sum()); bad+=b; seen+=v.size
                    if D%7==0 and not os.environ.get('MONOCTL'):
                        i=rg.randrange(len(Z)); j=rg.randrange(len(tt)); q=end(int(tt[j]),D,kd,lambda d:h0[d][S0[c0+i]],S0[c0+i]); cmpn+=1
                        if q!=v[i,j]: sys.exit('MONO: my formula %d is not end() %d at t %d D %d kd %d'%(v[i,j],q,tt[j],D,kd))
        print('  every state before 1:30: %d states, %d values, a later start with a smaller bound: %d; formula compared with the search at %d places. After 1:30 the bound is the start plus a fixed number'%(len(S0),seen,bad,cmpn),flush=True)
        if bad: sys.exit('ALARM: the lower bound falls with a later start, no result')
        memo.clear()
    if h1[0] and rnd==0 and os.environ.get('OUTF'):                # written out for a checker, see rules/FORMAT.md
        Fd=os.environ['OUTF']; V=[sorted(h0[0]),sorted(h1[0])]; full=sorted({k for k in open_all}); no={}
        with open(Fd+'/bounds.bin','wb') as w:
            for ph,hh in ((0,h0),(1,h1)):
                for k in V[ph]:
                    no[k]=len(no); row=[hh[d][k] for d in range(97)]; assert max(row)<65536 and row[0]==0; w.write(struct.pack('<97H',*row))
        with open(Fd+'/states.bin','wb') as w:
            for k in full: r=CLS.get(k,k); w.write(k+struct.pack('<H',no[r]))
        with open(Fd+'/classes.bin','wb') as w:
            for k in no: w.write(k)
        with open(Fd+'/best.txt','w') as w:
            print('damage up0 up1 best0 best1',file=w)
            for d in range(97): print(d,r0[d],r1[d],u0[d],u1[d],file=w)
        import random
        g=random.Random(9); ex=[]
        for _ in range(4000):
            ph=g.randrange(2); k=V[ph][g.randrange(len(V[ph]))]; kd=g.randrange(3); D=g.randrange(1,NEED[kd]+1); t=g.randrange(140,1810) if not ph else g.randrange(1810,2383); ex.append((no[k],t,D,kd,rem(t,k,D,kd)))
        with open(Fd+'/examples.txt','w') as w:
            print('class frame damage_needed falls bound',file=w); [print(*e,file=w) for e in ex]
        print('WRITTEN',len(V[0]),len(V[1]),len(full)); memo.clear()
    rnd+=1; print('round %d: %d hit states before, %d after 1:30; 96 from the bell %d, 56 up %d, 40 up %d; after 1:30: 40 up %d, 40 best %d; lower estimate %d'%(rnd,len(h0[0]),len(h1[0]),h0[96][START],r0[56],r0[40],r1[40],u1[40],rem(3,START,96,0)),flush=True)
    B=collections.defaultdict(dict); B[3][(START,96,0)]=None; best=None; wa,wx,wm=set(),{},set(); new=set(); opn=collections.Counter(); needm={}; tot=0; mdn=0; stays=0
    for t in range(3,T+1):
        if t not in B: continue
        todo=list(B[t])
        while todo:
            s=todo.pop(); k,D,kd=s; tot+=1
            def go(t2,s2,src=(t,s)):
                if t2>T or s2 in B[t2] or rem(t2,*s2)>T: return
                B[t2][s2]=src
                if t2==t: todo.append(s2)
            if D<=0:
                if kd==2: best=(t,s); break
                for y in RT[k[0]]: go(t,(y,NEED[kd+1],kd+1))
                continue
            if k[0]: L=[(k+INV,P)] if k+INV in P else []; new|=set() if L else {k}
            else:
                L=[]
                if k+INV in A: L.append((k+INV,A))
                else: wa.add(k+INV)
                if k+INV in A and t+A[k+INV][0]>=EV:
                    if EV-t>MF: KX=[k+struct.pack('<H',EV-t)]
                    else:
                        KX=set()
                        for m in MEM.get(k,[k]):
                            kx=m+struct.pack('<H',EV-t)
                            if kx in XC: KX.add(XC[kx])
                            else: wm.add(kx)
                    for kx in KX:
                        if kx in X: L.append((kx,X))
                        else: wx[kx]=min(wx.get(kx,BIG),rem(t,k,D,kd))
            for kk,E in L:
                cut,hits,md=E[kk]; inv=kk[K1:]==INV
                ok=(lambda dt: True) if k[0] else (lambda dt: t+dt<EV) if inv else (lambda dt: t+dt>=EV)
                for dt,dm,y in hits:
                    if ok(dt):
                        go(t+dt,(y,max(0,D-dm),kd))
                        if D<=dm and STAY: stays+=1; go(t+dt,(y,1,kd))      # he may also stay up: he can have more health than 56 or 40 after a count, and wins 4 back when he hits ($815A). After 1:30 a later fall is no help, before it nothing says so
                for dt,ph in md:
                    if ok(dt):
                        mdn+=1
                        for y in RM[ph]: go(t+dt,(y,D,kd))
                if inv and not k[0] and t+cut>=EV: continue      # the crossing list goes further
                c=t+cut+1; late= c+u1[max(0,D-5)]+sum(r1[n] for n in NEED[kd+1:]) if k[0] or c>=EV else min(end(c,max(0,D-5),kd,lambda d:u0[d],'u') if D>5 else (end(c,NEED[kd+1],kd+1,lambda d:r0[d],None) if kd<2 else c),BIG)
                if late<=T: opn[(k[0],cut)]+=1; needm[kk]=max(needm.get(kk,0),late)
        if best: break
    print('  %d situations, Mac down used %d times, enough damage but still up %d times, best end %s; lists missing: %d all, %d crossing; OPEN beyond the cut %d %s'%(tot,mdn,stays,best and best[0],len(wa),len(wx),sum(opn.values()),dict(opn)),flush=True)
    if wm: mergex(wm); continue
    if best and not wa and not wx: break
    if wa: make(A,wa,'all arrival frames',O+'.a',False); remap()
    if wx: make(X,sorted(wx,key=wx.get)[:40 if not h1[0] else 400],'crossing 1:30',O+'.x',False); remap()
    if wa or wx: continue
    if new: sys.exit('ALARM: hit states without a list, no result')
    if not opn: print('NO END BY FRAME %d (hits and falls after any wait included)'%T); break
    ks=[k for k in needm]; cur=max((P if k[0] else A if k[K1:]==INV else X)[k][0] for k in ks); mm=next((m for m in (30,60,120,240) if m>margins['m']),None)
    if mm is None: print('open situations remain'); break
    margins['m']=mm; print('  larger margin %d for %d states'%(mm,len(ks)),flush=True)
    make(P,[k for k in ks if k[0]],'min',O+'.p',True,mm); make(A,[k for k in ks if not k[0] and k[K1:]==INV],'all',O+'.a',False,mm); make(X,[k for k in ks if k[K1:]!=INV],'crossing',O+'.x',False,mm); remap()
if best:
    t,s=best; W=[]
    while True:
        W.append((t,s)); p=B[t][s]
        if p is None: break
        t,s=p
    W.reverse(); print('least end: frame %d'%best[0]); print(' '.join('%d:%d%s'%(t,s[1],"'"*s[2]) for t,s in W)); open(O+'.line','wb').write(b''.join(struct.pack('<4i',t,s[1],s[2],s[0][0])+s[0] for t,s in W))
