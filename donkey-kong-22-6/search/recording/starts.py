# starts.py LOG : share of coin times that give seven rivets, 95% interval (Wilson), and how it depends on the start bytes
import re,sys,math
from collections import Counter
R=[]
for l in open(sys.argv[1]):
    m=re.match(r'coin (\d+): play starts after (\d+) frames, 6018/6019/601A = (\w\w) (\w\w) (\w\w): (SEVEN|no) at play frame (\d+), best (\d+)',l)
    if m: R.append((int(m[1]),int(m[2]),int(m[3],16),int(m[4],16),int(m[5],16),m[6]=='SEVEN',int(m[7]),int(m[8])))
def w(k,n,z=1.96):
    p=k/n; d=1+z*z/n; c=(p+z*z/2/n)/d; h=z*math.sqrt(p*(1-p)/n+z*z/4/n/n)/d; return '%d of %d = %.1f%% (%.1f to %.1f)'%(k,n,100*p,100*(c-h),100*(c+h))
print('all:',w(sum(r[5] for r in R),len(R))); print('best rivets:',sorted(Counter(r[7] for r in R).items())); print('frame of the seventh rivet:',sorted(Counter(r[6] for r in R if r[5]).items()))
D={}
for r in R: D.setdefault((r[1],r[2],r[3],r[4]),r)
print('different (start frame, 6018, 6019, 601A):',len(D),' seven in',w(sum(r[5] for r in D.values()),len(D)))
E={}
for r in R: E.setdefault(r[4],[]).append(r[5])
print('different values of 601A:',len(E))
def grp(n,f):
    g={}
    for r in R: g.setdefault(f(r),[]).append(r[5])
    k=sum(sum(v) for v in g.values())/len(R); x=sum((sum(v)-k*len(v))**2/(len(v)*k*(1-k)) for v in g.values()) if 0<k<1 else 0
    print('%-28s'%n,'  '.join('%s: %d/%d'%(a,sum(v),len(v)) for a,v in sorted(g.items())),'  chi2 %.1f, %d df'%(x,len(g)-1))
grp('6018 mod 4',lambda r:r[2]&3); grp('6019 mod 4',lambda r:r[3]&3); grp('601A mod 8',lambda r:r[4]&7); grp('601A block of 32',lambda r:r[4]>>5); grp('6018 block of 64',lambda r:r[2]>>6); grp('6019 block of 64',lambda r:r[3]>>6); grp('coin time block of 50',lambda r:r[0]//50*50)
