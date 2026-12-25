"""Untrusted search for fastest legal input sequences; prints Lean definitions.  Lean replays them."""
import sys
sys.path.insert(0,__file__.rsplit('/',1)[0])
from gen_cert import nxt,reach,LINE
def best(phase,N):
    cur={(r,0,h,h,0):(0,None,None) for r in range(0,31,3) for h in (0,1)}; hist=[]
    for j in range(N):
        fr=2*((phase+j)%8); m=N-1-j; n={}
        for s,(d,_,_) in cur.items():
            d2=d+s[4]
            if d2>=LINE:
                mv=[]; hist.append(cur); q=s
                for i in range(j,0,-1):
                    _,p,a=hist[i][q]; mv.append(a); q=p
                return q,mv[::-1],j+1
            for fire in (0,1):
                for left in (0,1):
                    t=nxt(s,fire,left,fr)
                    if t is None or d2+reach(t[4],m)<LINE: continue
                    if t not in n or n[t][0]<d2: n[t]=(d2,s,(fire,left))
        hist.append(cur); cur=n
    return None
name={(0,0):'idle',(1,0):'gas',(0,1):'clutch',(1,1):'both'}
def rle(m):
    out=[]
    for a in m:
        if out and out[-1][1]==a: out[-1][0]+=1
        else: out.append([1,a])
    return out
def false_start():
    # 90 timed steps with an early shift: forward search with releases allowed before the clock
    pass
for f in range(0,16,2):
    p=(f//2+79)%8
    for N in (167,168):
        r=best(p,N)
        if r: break
    q,mv,t=r; R,h=q[0]//3,q[2]
    pre=[(0,0)]*(79-R)+[(1,0)]*R
    if h: pre[-1]=(pre[-1][0],1)
    seq=pre+mv+[(0,0)]
    print(f'-- frame {f}: {t} timed steps, {len(seq)} steps')
    print(f'def best{f} : List (Nat × Input) :=\n  ['+', '.join(f'({n}, {name[a]})' for n,a in rle(seq))+']')
# false start: may shift during the countdown
def fs(f,cnt):
    cur={(0,0,0,0,0):(0,None,None)}; hist=[]
    for k in range(400):
        n={}
        for s,(d,_,_) in cur.items():
            d2=d+s[4]
            if d2>=LINE:
                mv=[]; hist.append(cur); q=s
                for i in range(k,0,-1):
                    _,p,a=hist[i][q]; mv.append(a); q=p
                return mv[::-1]+[(0,0)],k-79+1
            for fire in (0,1):
                for left in (0,1):
                    t=nxt(s,fire,left,(f+2*k)&255)
                    if t is None: continue
                    if t not in n or n[t][0]<d2: n[t]=(d2,s,(fire,left))
        hist.append(cur); cur=n
mv,t=fs(0,158)
print(f'-- false start: {t} timed steps, {len(mv)} steps')
print('def falseStart : List (Nat × Input) :=\n  ['+', '.join(f'({n}, {name[a]})' for n,a in rle(mv))+']')
