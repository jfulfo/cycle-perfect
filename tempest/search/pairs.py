# possible heights per wave from my own runs (spk/WAVE.txt), then waves needed for the accepted sets
import re,itertools,glob,collections
FULL={0x1e+9*k for k in range(24) if 0x1e+9*k<0xf0}; HALF={0x19+9*k for k in range(24) if 0x19+9*k<0xf0}
S=[tuple(int(x,16) for x in l.split()[:9]) for l in open('goal_sets.txt') if l.strip()]
W={}
for f in glob.glob('spkd/*.txt'):
    t=open(f).read()
    m=re.search(r'wave (\d+): .*spd ([0-9A-F]{4}).*types((?: [0-9A-F]{2}){10}) open (\w\w)',t)
    if not m: continue
    w=int(m[1]); v=0x10000-int(m[2],16); ty=[int(x,16) for x in m[3].split()]
    g=lambda k:{int(x,16) for x in re.search(r'^ %s(.*)$'%k,t,re.M)[1].split() if len(x)==2}
    e=int(re.search(r'entering (\d+)',t)[1]); odd=int(re.search(r'multiple of the speed (\d+)',t)[1])
    fr=sorted(int(x,16) for x in re.search(r'^ FRAC(.*)$',t,re.M)[1].split())
    n=collections.Counter()
    for lo in range(0,256,8):
        for h in {q>>8 for q in range(0xf000+lo,0x1fff,-v)}: n[h]+=1
    W[w]=dict(v=v,mn=ty[3],mx=ty[8],open=m[4]!='00',seen=g('SEEN'),kill=g('KILL'),e=e,odd=odd,fr=fr,n=n)
if __name__=='__main__':
    print("wave speed closed spikers | entries bad-moves fractions(all mult of 8) | possible(20-EF) seen | seen-not-possible killed-not-explained")
    for w in sorted(W):
        a=W[w]; P={h for h in a['n'] if 0x20<=h<0xf0}; s={h for h in a['seen'] if 0x20<=h<0xf0}; k={h for h in a['kill'] if 0x20<=h<0xf0}-P-FULL-HALF
        print(w,"%.3f"%(a['v']/256),"open" if a['open'] else "closed","%d-%d"%(a['mn'],a['mx']),"|",a['e'],a['odd'],len(a['fr']),all(x%8==0 for x in a['fr']),"|",len(P),len(s&P),"|",["%02X"%x for x in sorted(s-P)],["%02X"%x for x in sorted(k)])
