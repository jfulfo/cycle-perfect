# bestx MAXH EXTRA KINDS: ARITHMETIC. Like bestset, two ghosts before each event, and up to EXTRA more ghosts eaten after it (400, 1,200, 2,800). HAVE=1: only dots of plays we have.
import sys,os
src=open('tools/twohits.py').read(); exec(src[:src.index('def run(')])
KEEP=1400; MAXH=int(sys.argv[1]); X=[0,400,1200,2800][:int(sys.argv[2])+1]; ONLY=sys.argv[3]; HAVE=os.environ.get('HAVE')
def evs(L):
    o=[]
    if L in (9,12,13,15,16,18):
        if 'b' in ONLY: o+=[('before',d,10*(d-1)+640,2) for d in (58,61,64,67)]
        if 's' in ONLY: o+=[('screen',d,10*(d-1)+640,2) for d in ((72,76,78,82,86,90,94,98,102) if HAVE else range(70,112,5))]
        if 'e' in ONLY: o+=[('eaten',d,10*(d-1)+640+F[L],1) for d in ((100,108,112,118,120,124,130,132) if HAVE else range(78,142,5))]
    if L in (5,7,8): o+=[('before',d,10*(d-1)+640,2) for d in (60,66)]+[('eaten',112,1110+640+F[L],1)]
    return o
st={(0,0,(0,0)):{0:()}}; best={}
for L in (5,7,8,9,12,13,15,16,18):
    new={}
    for (h,a,r),d in st.items():
        if h>=MAXH: continue
        A=sorted(bt(r,a,L))
        for s,pl in d.items():
            for (nm,dt,pre,fl) in evs(L):
                for g in A:
                    if 9800<=(P[L]+s+pre-g)%10000<=9990:
                        q=new.setdefault((h+1,L,(2,fl)),{})
                        for x in X:
                            t=s-g+4600+x
                            if t not in q: q[t]=pl+((L,nm,dt,g,x),)
                        break
    for k,d in new.items():
        top=max(d); st[k]={t:p for t,p in d.items() if t>top-KEEP}
        for t,p in d.items():
            b=best.setdefault(k[0],[]); 
            if len(b)<60 or t>b[-1][0]: b.append((t,p)); b.sort(key=lambda z:-z[0]); del b[60:]
for h in sorted(best):
    seen=set()
    for t,p in best[h]:
        k=tuple(z[0] for z in p)
        if k in seen: continue
        seen.add(k); print(h,f'{3333360+t:,}',' '.join(f'[{l} {n} {d}, -{g}, +{x}]' for l,n,d,g,x in p))
        if len(seen)>=2: break
