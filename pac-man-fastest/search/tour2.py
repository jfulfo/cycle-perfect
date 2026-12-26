# tour2.py maze.txt PHASES [seconds]: least number of moving half-steps, corridor model with exact turn costs. PHASES 3: fruit after 70..144 dots and after 170 dots; 1: no fruit.
import sys,time,collections,numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import csr_matrix,coo_matrix
from scipy.sparse.csgraph import maximum_flow,breadth_first_order
rowsM=[l.split() for l in open(sys.argv[1])]; P=int(sys.argv[2]); TL=float(sys.argv[3]) if len(sys.argv)>3 else 600; PS=int(sys.argv[5]) if len(sys.argv)>5 else 5; MAXA=int(sys.argv[4]) if len(sys.argv)>4 else 144
T={}
for l,h,o,d in rowsM: T[int(l),int(h)]=int(d)
DL=[0,1,0,-1];DH=[-1,0,1,0]
nh=lambda h:((h-0x1e)&31)+0x1e
def cost(d,e): return 8 if d==e else 1 if (d^2)==e else (4 if e in(1,2) else 5)
def nb(t): return [(k,(t[0]+DL[k],nh(t[1]+DH[k]))) for k in range(4) if (t[0]+DL[k],nh(t[1]+DH[k])) in T]
FT=(0x32,0x2e)   # fruit pixel = right edge of this tile (entering it leftwards)
J={t for t in T if len(nb(t))>=3}
if P==3: J|={FT}
# corridors from each junction
cor=[] # (j,d,tiles,dirs_in,end junction, arrival dir)
for j in sorted(J):
    for d,t in nb(j):
        ts=[];ds=[];cd=d
        while t not in J:
            ts.append(t);ds.append(cd); cd=[k for k,_ in nb(t) if k!=(cd^2)][0]; t=(t[0]+DL[cd],nh(t[1]+DH[cd]))
        cor.append((j,d,ts,ds,t,cd))
nodes={}
def nid(*k): return nodes.setdefault(k,len(nodes))
cst=[];U=[];arcs=[] # arcs (u,v,var)
def var(c,u): cst.append(c);U.append(u);return len(cst)-1
cov=collections.defaultdict(list) # (p,tile) -> vars covering it
ent=collections.defaultdict(list) # (p,tile) -> [node]: where flow must come from
endv=[];END=nid('end')
def arc(u,v,c,ub,tiles=(),p=0):
    k=var(c,ub);arcs.append((u,v,k))
    for t in tiles:
        if T[t]: cov[p,t].append(k)
    return k
BON=2.8125;kind=[];endj=collections.defaultdict(list)
for p in range(P):
    for j in sorted(J):
        ins=[d for d in range(4) if any(c[4]==j and c[5]==d for c in cor)]; outs=[c[1] for c in cor if c[0]==j]
        # an in-out or reversal returns with direction opposite to an exit
        for d in sorted(set(ins)|{o^2 for o in outs}):
            a=nid('A',p,j,d)
            for o in outs:
                c=cost(d,o)
                if j==FT and P==3:
                    # fruit pixel reached: entering leftwards (d=2) at once; rightwards (d=0) after 7 more steps
                    if d==2: arc(a,nid('D',p,j,o),c,3); continue
                    if o==0: arc(a,nid('D',p,j,o),8,3)
                    else: arc(a,nid('D',p,j,o),1,3)
                    continue
                arc(a,nid('D',p,j,o),c,3)
            if j==FT and P==3 and p<P-1:
                for o in outs:
                    if d==2: arc(a,nid('D',p+1,j,o),cost(d,o),1)
                    else: arc(a,nid('D',p+1,j,o),8 if o==0 else 14,1)
            if p==P-1 and T[j]: endv.append(arc(a,END,-BON if T[j]==2 else 0,1)); endj[j].append(endv[-1])
    for ci,(j,d,ts,ds,e,ad) in enumerate(cor):
        u=nid('D',p,j,d); c=0; pre=[]
        dirs=ds+[ad]
        # leaving cost is in the turn arc (entering first tile). then step costs
        cum=[0]
        for i in range(1,len(ts)+1): cum.append(cum[-1]+cost(dirs[i-1],dirs[i]))
        kind.append(('z',ci,0,arc(u,nid('A',p,e,ad),cum[-1],2,list(ts),p)))
        for i,t in enumerate(ts):
            if not T[t]: continue
            # turn round in tile i: back cost
            back=1; seq=[x^2 for x in reversed(ds[:i+1])]  # directions going back out of tiles i..0: leaving tile i dir seq[0]
            for q in range(1,len(seq)): back+=cost(seq[q-1],seq[q])
            kind.append(('io',ci,i,arc(u,nid('A',p,j,d^2),cum[i]+back,1,ts[:i+1],p)))
            if p==P-1: endv.append(arc(u,END,cum[i]-(BON if T[t]==2 else 0),1,ts[:i+1],p)); kind.append(('e',ci,i,endv[-1]))
# junction dots
for (u,v,k) in list(arcs): pass
rev={v:k for k,v in nodes.items()}
for u,v,k in arcs:
    n=rev[v]
    if n[0]=='A' and T[n[2]]: cov[n[1],n[2]].append(k)
SRC=nid('src'); s=(0x38,0x2e)
for p in (0,):
    arc(SRC,nid('A',0,(0x38,0x2f),2),8,1); arc(SRC,nid('A',0,(0x38,0x2c),0),9,1)
rev={v:k for k,v in nodes.items()}; NN=len(nodes)
dots=[t for t in T if T[t]]; print(len(dots),'dots',len(J),'junctions',len(cor),'exits',NN,'nodes',len(cst),'arcs')
Y={}
for p in range(P):
    for t in dots: Y[p,t]=var(0,1)
rows=[];lo=[];hi=[]
def con(t,l,h): rows.append(t);lo.append(l);hi.append(h)
In=collections.defaultdict(list);Out=collections.defaultdict(list)
for u,v,k in arcs: In[v].append(k);Out[u].append(k)
for n in range(NN):
    b=1 if n==SRC else -1 if n==END else 0
    con([(k,1) for k in Out[n]]+[(k,-1) for k in In[n]],b,b)
for p in range(P):
    for t in dots: con([(k,1) for k in cov[p,t]]+[(Y[p,t],-1)],0,np.inf)
for t in dots: con([(Y[p,t],1) for p in range(P)],1,1)
if P==3:
    con([(Y[0,t],1) for t in dots],70,MAXA); con([(Y[p,t],1) for t in dots for p in (0,1)],170,np.inf)
NV=len(cst)
def solve(tl,integ):
    r=[];c=[];v=[]
    for i,t in enumerate(rows):
        for k,x in t: r.append(i);c.append(k);v.append(x)
    A=coo_matrix((v,(r,c)),shape=(len(rows),NV)).tocsr()
    return milp(np.array(cst,float),constraints=LinearConstraint(A,lo,hi),bounds=Bounds(0,np.array(U,float)),integrality=np.ones(NV)*integ,options=dict(time_limit=tl,mip_rel_gap=0))
A0=np.array([a[0] for a in arcs]);A1=np.array([a[1] for a in arcs]);AK=np.array([a[2] for a in arcs])
arcof={k:i for i,k in enumerate(AK)}
seen=set()
def separate(x):
    cap=np.rint(np.maximum(x[AK],0)*100000).astype(np.int32);nz=cap>0;n=0;done={}
    for (p,t),yk in Y.items():
        y=x[yk]
        if y<1e-3: continue
        ks=cov[p,t]; key=(p,tuple(ks))
        if key in done and done[key]>=y-1e-6: continue
        done[key]=y
        # sink: the tails of the arcs that cover t, with the capacity of those arcs
        ci=np.array([arcof[k] for k in ks]); S=NN
        m=nz.copy(); 
        C=csr_matrix((np.r_[cap[m],cap[ci]],(np.r_[A0[m],A0[ci]],np.r_[A1[m],np.full(len(ci),S)])),shape=(NN+1,NN+1))
        f=maximum_flow(C,SRC,S)
        if f.flow_value>=y*100000-600: continue
        R=(C-f.flow).tocsr();R.data=np.maximum(R.data,0);R.eliminate_zeros()
        reach=np.ones(NN+1,bool);reach[breadth_first_order(R.T.tocsr(),S,return_predecessors=False)]=False
        cut=collections.Counter()
        for k in AK[reach[A0]&~reach[A1]]: cut[int(k)]=1
        for i in ci:
            if reach[A0[i]]: cut[int(AK[i])]=1
        key2=(yk,tuple(sorted(cut)))
        if key2 in seen: continue
        seen.add(key2);con([(k,1) for k in cut]+[(yk,-1)],0,np.inf);n+=1
    return n
# parity cuts: for a set S of junctions without the start, with an odd number of dotted corridors leaving it
byc=collections.defaultdict(list)
for kd,ci,i,k in kind: byc[ci].append((kd,i,k))
mate={}
for a,(j,d,ts,ds,e,ad) in enumerate(cor):
    for b,(j2,d2,ts2,ds2,e2,ad2) in enumerate(cor):
        if j2==e and d2==(ad^2) and e2==j: mate[a]=b
adj=collections.defaultdict(set)
for c in cor: adj[c[0]].add(c[4])
def subsets(mx):
    out=set(frozenset([j]) for j in J); fr=set(out)
    for _ in range(mx-1):
        nx=set()
        for S in fr:
            for a in S:
                for b in adj[a]:
                    if b not in S: nx.add(S|{b})
        nx-=out; out|=nx; fr=nx
    return out
par=[]
for S in subsets(PS):
    w=collections.Counter(); od=0
    for a,(j,d,ts,ds,e,ad) in enumerate(cor):
        if j in S and e not in S:
            dt=[i for i,t in enumerate(ts) if T[t]]; b=mate[a]
            if dt: od+=1
            for kd,i,k in byc[a]: w[k]+= 1 if kd in('z','e') else 2
            for kd,i,k in byc[b]:
                if kd=='z': w[k]+=1
                elif dt and len(ts)-1-i<=dt[0]: w[k]+=2
    if od%2==0: continue
    for j in S:
        for k in endj[j]: w[k]+=1
    ins=[c for c in cor if c[0] in S and c[4] in S]
    for a,c in enumerate(cor):   # end inside a corridor within S counts one departure
        if c[0] in S and c[4] in S:
            for kd,i,k in byc[a]:
                if kd=='e': w[k]+=1
    par.append((list(w.items()),od+1))
PK=np.array([k for t,_ in par for k,_ in t]);PV=np.array([x for t,_ in par for _,x in t]);PI=np.array([i for i,(t,_) in enumerate(par) for _ in t]); PR=np.array([r for _,r in par]); used=set()
PM=csr_matrix((PV,(PI,PK)),shape=(len(par),NV)); print(len(par),'parity sets')
def parity(x):
    v=PR-PM@x; o=np.argsort(-v)[:150]; n=0
    for i in o:
        if v[i]<1e-3: break
        if i in used: continue
        used.add(i); con(par[i][0],par[i][1],np.inf); n+=1
    return n
t0=time.time();integ=False
while True:
    s=solve(TL,integ)
    if s.x is None: print('none',s.message);break
    x=s.x if not integ else np.round(s.x); n=separate(x)+parity(x)
    print(f'{"int" if integ else "lp"} obj {s.fun:.3f} bound {s.mip_dual_bound} cuts {n} rows {len(rows)} t {time.time()-t0:.0f}s',flush=True)
    if integ and n==0: 
        rem=collections.defaultdict(list)
        for u,v,k in arcs:
            for _ in range(int(x[k])): rem[u].append(v)
        st=[SRC];path=[]
        while st:
            u=st[-1]
            if rem[u]: st.append(rem[u].pop())
            else: path.append(st.pop())
        path.reverse(); print(' '.join('%s%d:%02X,%02X%s'%(rev[n][0],rev[n][1],*rev[n][2],'RDLU'[rev[n][3]]) if len(rev[n])>1 else rev[n][0] for n in path))
        break
    if n==0: integ=True
