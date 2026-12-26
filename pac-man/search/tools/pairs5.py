# ARITHMETIC: which dots x (level 9) and z (level 13 or 15), fruit eaten, give five gains with the on-screen events at the dots we have
src=open('tools/twohits.py').read(); exec(src[:src.index('def run(')])
S=(76,78,80,82,84,86,88,90,92,94,96,98,102)
from collections import defaultdict
def step(st,L,ev,tag):
    new=defaultdict(dict)
    for (r,key),ss in st.items():
        A=sorted(bt(r[1],r[0],L)) if r else sorted(bt((0,0),0,L))
        for s in ss:
            for (d,pre,fl) in ev:
                g=next((g for g in A if 9800<=(P[L]+s+pre-g)%10000<=9990),None)
                if g is None: continue
                k=key+((L,d),) if tag else key
                new[((L,(2,fl)),k)][s-g+4600]=1
    out={}
    for k,d in new.items(): t=max(d); out[k]=[s for s in d if s>t-1500]
    return out
scr=lambda L:[(d,10*(d-1)+640,2) for d in S]; eat=lambda L:[(d,10*(d-1)+640+F[L],1) for d in range(78,144,2)]
import sys
def ini(): return {(None,()):[0]}
for A,B in ((12,15),(12,13)):
    st=step(ini(),9,eat(9),1)
    if B==15: st=step(st,12,scr(12),0); st=step(st,15,eat(15),1); st=step(st,16,scr(16),0); st=step(st,18,scr(18),0)
    else: st=step(st,12,scr(12),0); st=step(st,13,eat(13),1); st=step(st,15,eat(15),1); st=step(st,18,scr(18),0)
    best=defaultdict(lambda:-9**9)
    for (r,k),ss in st.items(): best[k]=max(best[k],max(ss))
    by=defaultdict(list)
    for k,t in best.items(): by[t].append(k)
    for t in sorted(by,reverse=1)[:4]: print(3333360+t,[tuple(f'{l}:{d}' for l,d in k) for k in by[t]][:40])
