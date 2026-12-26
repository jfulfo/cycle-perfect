# bestr MAXH: ARITHMETIC with REAL plays: only plays of the card with T near enough on each level (.tmp/xf_L.txt from xfer), extra ghosts only as many as stand within 8 tiles (at most 2); fruit on the screen at most 360 frames old.
import re,sys,collections
src=open('tools/twohits.py').read(); exec(src[:src.index('def run(')])
MAXH=int(sys.argv[1]); KEEP=int(sys.argv[2]) if len(sys.argv)>2 else 1400
near={}
for l in open('notes/nearby_after_event.txt'):
    m=re.search(r'dots +(\d+) n +(\d+) fruit (on, age|eaten at|none) +(\d+) \| at \S+ others ([\d ]+)\| (\S+)( TOGETHER)?',l)
    if m: near[m[6]]=(int(m[1]),int(m[2]),m[3],int(m[4]),sum(int(x)<=8 for x in m[5].split()),bool(m[7]))
XG={l.split()[1]:l.split()[0] for l in open('notes/extra_ghosts.txt')}
EV={}
for L in (9,12,13,15,16,18):
    o={}
    for l in open(f'.tmp/xf_{L}.txt'):
        w=l.split(); f=w[-1]
        if f not in near: continue
        d,n,fr,age,k,tog=near[f]
        if f'_L{L}_' in f: T=int(re.search(r'_L\d+_(\d+)_',f)[1])
        else:
            m=re.match(r'(\d+)',w[5]) if len(w)>6 else None; T=int(m[1]) if m else 0
        if not 50660<=T<=50690: continue
        if fr=='on, age' and age>310: continue
        key=(d,1 if fr=='eaten at' else 2)
        for x in range(3):
            if x and XG.get(f,'000')[x-1]=='0': continue
            if fr=='on, age' and age>(310,240,180)[x]: continue
            o.setdefault((key,x),[]).append((T,f))
    EV[L]=o; print(L,sorted((k[0][0],'eaten' if k[0][1]==1 else 'on',k[1]) for k in o))
for L in (5,7,8): EV[L]={((60,2),0):['60'],((66,2),0):['66'],((112,1),0):['112']}
X=[0,400,1200]
st={(0,0,(0,0)):{0:()}}; best={}
for L in (5,7,8,9,12,13,15,16,18):
    new={}
    for (h,a,r),d in st.items():
        if h>=MAXH: continue
        A=sorted(bt(r,a,L))
        for s,pl in d.items():
            for ((dt,fl),x) in EV[L]:
                pre=10*(dt-1)+640+(F[L] if fl==1 else 0)
                for g in A:
                    if 9800<=(P[L]+s+pre-g)%10000<=9990:
                        q=new.setdefault((h+1,L,(2,fl)),{}); t=s-g+4600+X[x]
                        if t not in q: q[t]=pl+((L,'eaten' if fl==1 else 'on',dt,g,X[x]),)
                        break
    for k,d in new.items():
        top=max(d); st[k]={t:p for t,p in d.items() if t>top-KEEP}
        for t,p in d.items(): best.setdefault(k[0],{})[p]=t
for h in sorted(best):
    seen=set()
    for p,t in sorted(best[h].items(),key=lambda x:-x[1]):
        k=tuple(z[0] for z in p)
        if k in seen: continue
        seen.add(k); print(h,f'{3333360+t:,}',' '.join(f'[{l} {n} {d}, -{g}, +{x}]' for l,n,d,g,x in p))
        if len(seen)>=3: break
