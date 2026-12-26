# wish: ARITHMETIC. As bestr.py, but some plays may still be missing: any dots 70-132, two more ghosts after the hit. Prints the best totals per number of missing plays, with the dot window of every missing play.
import sys
MISS=int(sys.argv[1]); ALLW=len(sys.argv)>2; sys.argv=['x','12','1']
b=open('tools/bestr.py').read(); exec(b[:b.index('X=[0,400,1200]')]); X=[0,400,1200]
OPT={}
for L in (10,11,14): EV[L]={}
for L in EV:
    o=[(dt,fl,x,0) for ((dt,fl),x) in EV[L]]
    if L>=9: o+=[(dt,fl,2,0) for dt in range(76,117,4) for fl in (1,2) if not(fl==1 and dt<96) and not(fl==2 and dt>88)] if ALLW else [(dt,fl,2,1) for dt in range(76,117,4) for fl in (1,2) if not(fl==1 and dt<96) and not(fl==2 and dt>88)]
    OPT[L]=o
st={(0,0,0,(0,0)):{0:()}}; res={}
for L in (5,7,8,9,10,11,12,13,14,15,16,18):
    new={}
    for (h,ms,a,r),d in st.items():
        A=sorted(bt(r,a,L))
        for s,pl in d.items():
            for dt,fl,x,c in OPT[L]:
                if ms+c>MISS: continue
                pre=10*(dt-1)+640+(F[L] if fl==1 else 0)
                for g in A:
                    if 9800<=(P[L]+s+pre-g)%10000<=9990:
                        q=new.setdefault((h+1,ms+c,L,(2,fl)),{}); t=s-g+4600+X[x]
                        if t not in q: q[t]=pl+((L,'eaten' if fl==1 else 'on',dt,g,X[x],c),)
                        break
    for k,d in new.items():
        top=max(d); st[k]={t:p for t,p in d.items() if t>top-700}
        for t,p in d.items(): res.setdefault((k[0],k[1]),{})[p]=t
def window(p,i):
    # dots allowed at event i with everything else fixed
    s=0;a=0;r=(0,0)
    for j,(L,n,d,g,x,c) in enumerate(p):
        fl=1 if n=='eaten' else 2
        if j==i:
            ok=[e for e in range(58,144) if 9800<=(P[L]+s+10*(e-1)+640+(F[L] if fl==1 else 0)-g)%10000<=9990]; return ok[0],ok[-1]
        s+=4600+x-g
for m in range(MISS+1):
    for h in range(4,12):
        if (h,m) not in res: continue
        seen=0; lv=set()
        for p,t in sorted(res[h,m].items(),key=lambda x:-x[1]):
            k=tuple(z[0] for z in p if z[5])
            if k in lv: continue
            lv.add(k); seen+=1
            print(f'missing {m}, hits {h}: {3333360+t:,}',' '.join((f'[{l} WISH {n} {window(p,i)[0]}-{window(p,i)[1]}, -{g}, +{x}]' if c else f'[{l} {n} {d}, -{g}, +{x}]') for i,(l,n,d,g,x,c) in enumerate(p)))
            if seen>=int(__import__("os").environ.get("SEEN","2")): break
