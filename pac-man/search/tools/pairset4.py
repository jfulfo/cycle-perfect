# pairset4: as pairset3, with WISHED single hits on levels 10, 11 and 14 as on level 12; # pairset3 (from pairset2): FOUR=levels on which the first hit may come after four eaten ghosts at the first energizer (no 2,400 lost, score 2,400 higher before)
# pairset2 MAXPAIRS X2 [LEVELS]: ARITHMETIC. As pairset.py, but the first hit of a pair may be any real play with the first fruit on the screen (0, 1 or 2 more ghosts); second hit at the fourth energizer, dots 100 up to the red ghost's limit. Prints the dots allowed for every second hit.
import sys,os
FO=[int(x) for x in os.environ.get('FOUR','').split(',') if x]
KP=int(os.environ.get('KP','9000')); MP=int(sys.argv[1]); X2=[int(x) for x in sys.argv[2].split(',')]; LV=[int(x) for x in sys.argv[3].split(',')] if len(sys.argv)>3 else [13,14,15,16,18]; LO=int(sys.argv[4]) if len(sys.argv)>4 else 110; sys.argv=['x','8','1']
b=open('tools/bestr.py').read(); exec(b[:b.index('X=[0,400,1200]')]); X=[0,400,1200]; EV[14]=dict((k,v) for k,v in EV[13].items())
EV[18].setdefault(((78,2),2),[(0,'wish')])
EV[10]=dict(EV[12]); EV[11]=dict(EV[12]) # WISH: no play exists on 10 and 11
def win(z): return 9800<=z%10000<=9990
st={(0,0,0,(0,0)):{0:()}}; best={}
for L in (9,10,11,12,13,14,15,16,18):
    new={}
    for (h,np,a,r),d in st.items():
        A=sorted(bt(r,a,L))
        for s,pl in d.items():
            for ((dt,fl),x,Q) in [(a,b,q) for a,b in EV[L] for q in ([0,2400] if L in FO else [0])]:
                pre=10*(dt-1)+640+Q+(F[L] if fl==1 else 0)
                if 1:
                    for g in A:
                        if win(P[L]+s+pre-g):
                            q=new.setdefault((h+1,np,L,(2,fl)),{}); t=s-g+4600+Q+X[x]
                            if t not in q: q[t]=pl+((L,('eaten' if fl==1 else 'on')+('4' if Q else ''),dt,g,X[x]),)
                            break
                if L in LV and np<MP and fl==2 and dt>=70:
                    for g in A:
                        B=P[L]+s+pre-g
                        if not win(B): continue
                        w=[d2 for d2 in range(max(LO,dt+10),164 if L<15 else 144) if win(B+10050+X[x]+F[L]+3050+10*(d2-dt-2))]
                        if not w: continue
                        for x2 in X2:
                            q=new.setdefault((h+2,np+1,L,(0,1)),{}); t=s-g+4600+Q+X[x]+7000+x2
                            if t not in q: q[t]=pl+((L,f'PAIR{4 if Q else str()} on {dt} and',f'{w[0]}-{w[-1]}',g,f'{X[x]}/{x2}'),)
                        break
    for k,d in new.items():
        top=max(d); st[k]={t:p for t,p in d.items() if t>top-KP}
        for t,p in d.items(): best.setdefault(k[1],{})[p]=t
for n in sorted(best):
    seen=set()
    for p,t in sorted(best[n].items(),key=lambda x:-x[1]):
        k=tuple((z[0],z[1][:4]) for z in p if z[0]>=9)
        if k in seen: continue
        seen.add(k); print(n,'pairs',f'{3333360+t:,}',' '.join(f'[{l} {a} {d}, -{g}, +{x}]' for l,a,d,g,x in p))
        if len(seen)>=3: break
