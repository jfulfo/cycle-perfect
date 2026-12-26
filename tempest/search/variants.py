# 9 spike bytes (lanes 7-15): digits -> index, knob and raw buttons -> value, store, RTS. Entry A=B2 X=1 Y=1 C=0 D=0.
# Ranks variants by how many bytes need an exactly timed kill. COMPUTED only.
import itertools,collections
G=set(range(0x1e,0xf0,9))|{0x20}
BASES=[b for b in range(256) for d in [(1-b)&255] if (d&15)<10 and d>>4<10 and d not in(0,1,2,5,9)
       and ((0x8e-b)&255)&15<10 and ((0x8e-b)&255)>>4<10 and 0x20<=b<=0xef]
def run(p,D,K,B):
    m={0x40:D,0x51:K,0x4c:B}; A,X,Y,C=0xb2,1,1,0; i=0
    rd=lambda a:m.get(a&255)
    while i<9:
        o=p[i]
        if o==0x60: return None if i!=8 else W
        a=p[i+1]; i+=2
        if o in(0x95,0x94,0x96,0x97):
            v,x={0x95:(A,X),0x94:(Y,X),0x96:(X,Y),0x97:(A&X,Y)}[o]; W=((a+x)&255,v); continue
        idx={5:0,6:0,7:0,4:0}.get(o&15,0)
        if o in(0xb5,0x75,0x55,0xf5,0xb4,0x15,0x35): v=rd(a+X)
        elif o in(0xb6,0xb7): v=rd(a+Y)
        else: v=rd(a)
        if v is None: return None
        if o in(0xa5,0xb5): A=v
        elif o in(0xa6,0xb6): X=v
        elif o in(0xa7,0xb7): A=X=v
        elif o in(0xa4,0xb4): Y=v
        elif o in(0x65,0x75): t=A+v+C; A=t&255; C=t>>8
        elif o in(0xe5,0xf5): t=A+(v^255)+C; A=t&255; C=t>>8
        elif o in(0x45,0x55): A^=v
        else: return None
    return None
ops=(0xa5,0xb5,0xa6,0xb6,0xa7,0xb7,0xa4,0xb4,0x65,0x75,0xe5,0xf5,0x45,0x55)
args=(0x40,0x3f,0x51,0x50,0x4c,0x4b)
res=[]
S=[(o,a) for o in ops for a in args]
import random; random.seed(1)
smp=[(d,k,b) for d in(0x14,0x39,0x93) for k in(0x10,0x47,0x9c,0xd3) for b in(0,0x10,0x20,0x40,0x60)]
for c in itertools.product(S,repeat=3):
    f=[x for u in c for x in u]
    if len({a+(1 if o&0x10 else 0) for o,a in c})<2: continue
    for st in(0x95,0x94,0x96,0x97):
        p=f+[st,0,0x60]; good=True
        for d in(0x14,0x39,0x93):
            vals=set()
            for k in(0x10,0x47,0x9c):
                for b in(0,0x20,0x40):
                    r=run(p,d,k,b)
                    if not r or r[0]!=d: good=False;break
                    vals.add(r[1])
                if not good: break
            if not good: break
            if len(vals)<7: good=False;break
        if good:
            for B in BASES: res.append(f+[st,B,0x60])
def cost(p): return sum(x not in G for x in p)
res.sort(key=lambda p:(cost(p),p))
print(len(res),"variants; bases","".join("%02X "%b for b in BASES)); print(collections.Counter(map(cost,res)))
for p in res[:40]: print(cost(p)," ".join("%02X"%x+("." if x in G else "*") for x in p))
open("variants.txt","w").write("\n".join("%d "%cost(p)+" ".join("%02X"%x for x in p) for p in res))
