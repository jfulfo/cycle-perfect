# which waves (one lost life between two of them) can make an accepted set. Run after the plays of all waves.
import itertools,sys
from pairs import W,S,FULL,HALF
C=sorted(w for w in W if not W[w]['open'] and W[w]['mx']>0 and w>=32); print("closed waves with spikers from 32 on:",C)
def p(h,w): return W[w]['n'].get(h,0)/32 if 0x20<=h<0xf0 else 0
A8={32:0xa8}
def solve(c,s,chips):
    # each height goes to the wave where one spiker hits it most often; chip heights are free
    pl=[]; cost=0; last=0; hard=0
    for h in s:
        if chips and (h in FULL or h==0xa8 and c[0]==32): pl.append((h,'chip',1)); continue
        b=max(c,key=lambda w:(p(h,w),-w)); q=p(h,b)
        if not q: return None
        pl.append((h,b,q)); cost+=1/q; hard+=1; last+= all(p(h,w)==0 for w in c[:-1])
    return cost,hard,last,pl
def show(r): return " ".join("%02X(%s%s)"%(h,b,"" if b=='chip' else " %.2f"%q) for h,b,q in r[3])
for n in (1,2,3):
    res=[]
    for c in itertools.combinations(C,n):
        ok=[(solve(c,s,True),s) for s in S]; ok=[x for x in ok if x[0]]
        if ok: res.append((c,len(ok),min(ok,key=lambda x:x[0][0]),min(x[0][2] for x in ok)))
    print("\n%d wave(s): %d combinations with accepted sets"%(n,len(res)))
    if n==2:
        for c,k,b,l in res: print(c,k,"sets; least number that only the later wave can make:",l,"| easiest:",show(b[0]),"| sum of 1/chance %.1f"%b[0][0])
    if n==3:
        res.sort(key=lambda r:r[2][0][0]); print("ten easiest"); 
        for c,k,b,l in res[:10]: print(c,k,"sets | ",show(b[0]),"| %.1f"%b[0][0])
        r3=[r for r in res if r[0][0]==32]; print("with 32 first: ",len(r3)); 
        for c,k,b,l in r3[:6]: print(c,k,"sets | ",show(b[0]),"| %.1f"%b[0][0])
