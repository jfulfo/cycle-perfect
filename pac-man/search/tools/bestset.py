# bestset: ARITHMETIC. Best sets of events with two ghosts before each. Family 9-18: event before the first fruit (58-69 dots), with it on the screen and eaten later (70-110), or after it was eaten (78-143). Levels 5, 7, 8: before (60, 66) or eaten (112).
import sys
src=open('tools/twohits.py').read(); exec(src[:src.index('def run(')])
KEEP=3500; MAXH=int(sys.argv[1]); ONLY=sys.argv[2]
def evs(L):
    o=[]
    if L in (9,12,13,15,16,18):
        if 'b' in ONLY: o+=[('before',d,10*(d-1)+640,2) for d in range(58,70,2)]
        if 's' in ONLY: o+=[('screen',d,10*(d-1)+640,2) for d in range(70,112,4)]
        if 'e' in ONLY: o+=[('eaten',d,10*(d-1)+640+F[L],1) for d in range(78,142,5)]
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
                        q=new.setdefault((h+1,L,(2,fl)),{}); t=s-g+4600
                        if t not in q: q[t]=pl+((L,nm,dt,g),)
                        break
    for k,d in new.items():
        top=max(d); st[k]={t:p for t,p in d.items() if t>top-KEEP}
        for t,p in d.items(): best.setdefault(k[0],{})[p]=t
for h in sorted(best):
    seen=set()
    for p,t in sorted(best[h].items(),key=lambda x:-x[1]):
        k=tuple((l,n) for l,n,_,_ in p)
        if k in seen: continue
        seen.add(k); print(h,f'{3333360+t:,}',' '.join(f'[{l} {n} {d}, -{g}]' for l,n,d,g in p))
        if len(seen)>=4: break
