"""The decimal-adjust fault in MAME up to 0.289, in one self-contained test.
  python3 -I dabtest.py z8000dab.h [CAPTURES] [ADDS]
z8000dab.h: src/devices/cpu/z8000/z8000dab.h of MAME 0.289 (or any version from 0.149 on).
CAPTURES: folder golden/z8001 of github.com/tpaxia/z8000_test (dab_sweep_*.json, measured on a real Z8001).
ADDS: a log of one MAME game, lines "frame points-in-1/100 score-after(hex)"; replayed with each rule."""
import json,re,sys
src=open(sys.argv[1]).read(); T=[int(x,16) for x in re.findall(r'0x([0-9a-fA-F]+)',src[src.index('{'):])]; assert len(T)==0x800
b2=lambda n:(n//10)<<4|n%10
isb=lambda x:(x&15)<10 and x>>4<10
def table(r,c,h,s): v=T[r|c<<8|h<<9|s<<10]; return v&255,v>>8&1
def master(r,c,h,s):           # the rule of MAME's master branch, December 2026 (src/devices/cpu/z8000/z8000ops.hxx, BSD-3-Clause, copyright holders Juergen Buchmueller, Ernesto Corvi), written again here
    k=-1 if s else 1
    if h or (r&15)>9: r=(r+6*k)&255
    hi=c or r>>4>9
    return ((r+0x60*k)&255 if hi else r),int(hi)
def zilog(r,c,h,s):            # adding: the table in Zilog's manual (March 1981, instruction DAB)
    k=-1 if s else 1
    if s: lo,hi=h,c
    else: lo,hi=h or (r&15)>9, c or r>0x99
    return (r+k*(6*bool(lo)+0x60*bool(hi)))&255,int(bool(hi))
R={'MAME 0.289 table':table,'MAME master rule':master,"Zilog's manual":zilog}
if len(sys.argv)>2 and sys.argv[2]!='-':
    G={}
    for s in (0,1):
        for c in (0,1):
            for h in (0,1):
                m=json.load(open(f"{sys.argv[2]}/dab_sweep_{'sub' if s else 'add'}_c{c}h{h}.json"))['memory']
                for v in range(256): w=m[str(0x600+2*v)]; G[v,c,h,s]=(w>>8,w>>7&1)
    R['real Z8001 capture']=lambda r,c,h,s:G[r,c,h,s]
def add(f,a,b,c): t=a+b+c; return f(t&255,t>>8,int((a&15)+(b&15)+c>15),0)
def sub(f,a,b,c): t=a-b-c; return f(t&255,int(t<0),int((a&15)-(b&15)-c<0),1)
for name,f in R.items():
    A=[(a,b,c) for a in range(100) for b in range(100) for c in (0,1) if add(f,b2(a),b2(b),c)!=(b2((a+b+c)%100),(a+b+c)//100)]
    B=[(a,b,c) for a in range(100) for b in range(100) for c in (0,1) if sub(f,b2(a),b2(b),c)!=(b2((a-b-c)%100),int(a-b-c<0))]
    n=0                        # the game's bonus counter: 20 off at a time, two bytes, from every table value
    for v in (4000,2000,1400,1000,800,600,400,200):
        while v:
            x=b2(v//100)<<8|b2(v%100); lo,c=sub(f,x&255,0x20,0); hi,c=sub(f,x>>8,0,c); v-=20; n+=(hi<<8|lo)!=(b2(v//100)<<8|b2(v%100))
    print(f'{name:19} wrong additions {len(A):5} of 20000, wrong subtractions {len(B):5} of 20000, wrong steps of the bonus counter {n}')
print('\nby hand (a + b + carry in: raw byte, half carry -> result, carry):')
for a,b,c in ((7,9,0),(6,9,1),(6,19,1),(60,99,1)):
    r=b2(a)+b2(b)+c; print(f'  {a:02}+{b:02}+{c}: raw {r&255:02x} H={int(a%10+b%10+c>15)} C={r>>8}; true {(a+b+c)%100:02} carry {(a+b+c)//100}; '+'; '.join(f'{n} %02x carry %d'%add(f,b2(a),b2(b),c) for n,f in R.items()))
if len(sys.argv)>3:
    L=[l.split() for l in open(sys.argv[3])]; n=len(L)
    while L[n-1][1]=='20000': n-=1      # the time bonus at the end
    print('\nreplay of one game,',len(L),'additions')
    for name,f in R.items():
        x=int(L[0][2],16); bad=0; b4=0
        for i,l in enumerate(L[1:],1):
            q=int(str(int(l[1])),16); c=0; y=0
            for k in range(4): d,c=add(f,x>>8*k&255,q>>8*k&255,c); y|=d<<8*k
            bad+=y!=int(l[2],16); x=y; b4=x if i==n-1 else b4
        print(f'  {name:19} before the time bonus {b4>>8:06x}.{b4&255:02x}, end {x>>8:06x}.{x&255:02x}; running total differs from MAME after {bad} additions')
    print('  plain sum of all points  %.2f,'%(sum(int(l[1]) for l in L)/100),' MAME showed %06x.%02x'%(int(L[-1][2],16)>>8,int(L[-1][2],16)&255))
