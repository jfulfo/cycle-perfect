# twohits: ARITHMETIC ONLY. Best games with one or more hits (one wrong sum of +9,800 each) in one game with one coin, everything else perfect except what is named.
# An event is (level, ghosts eaten at each energizer before it, fruit, dots). In the event one ghost is eaten (its 200 are inside the 9,800) and the three others are lost (2,800).
# Score rule: 9,800-9,990 mod 10,000 before the energizer. Points can be given up between hits only in the exact amounts that ghost chains and fruits allow.
F=[0,100,300,500,500,700,700,1000,1000,2000,2000,3000,3000]+[5000]*7
G=(0,1600,2400,2800,3000) # given up per energizer with 4,3,2,1,0 ghosts
E=(3000,1400,600,200,0)
blue=lambda L:L<17 or L==18
LIM=10200
def add(S,o): return {a+b for a in S for b in o if a+b<=LIM}
full=lambda L:2600+2*F[L]+(12000 if blue(L) else 0)
P={1:0}
for L in range(1,20): P[L+1]=P[L]+full(L)
def between(rest,a,b): # rest = (energizers left, fruits left) on level a after its hit
    S={0}
    if a:
        for _ in range(rest[1]): S=add(S,(0,F[a]))
        for _ in range(rest[0]): S=add(S,G)
    for L in range(a+1,b):
        for _ in range(2): S=add(S,(0,F[L]))
        if blue(L):
            for _ in range(4): S=add(S,G)
    return S
memo={}
def bt(r,a,b):
    if (r,a,b) not in memo: memo[r,a,b]=between(r,a,b)
    return memo[r,a,b]
def events(L,kinds):
    out={}
    for pr in kinds:
        k=len(pr); gp=sum(pr); lost=3000*k-gp
        for fr,lo,hi,fl,left,nm in ((0,20,69,0,2,'before the fruit'),(0,70,150,0,2,'fruit on the screen, eaten later'),(1,72,150,0,1,'fruit eaten'),(0,72,150,F[L],1,'fruit missed')):
            for d in range(lo,hi+1):
                pre=10*(d-1)+40*k+gp+fr*F[L]; net=9800-2800-lost-fl
                key=(pre//10%1000,net,3-k,left)
                x=out.setdefault((pre,net,3-k,left),[L,pr,nm,d,d]); x[3]=min(x[3],d); x[4]=max(x[4],d)
    return out
def run(types,maxh):
    # state: (number of hits, last level, rest) -> {shift: plan}
    st={(0,0,(0,0)):{0:()}}; best={}
    for L in range(5,19):
        if L not in types: continue
        ev=events(L,types[L]); new={}
        for (h,a,r),d in st.items():
            if h>=maxh: continue
            A=sorted(bt(r,a,L))
            for s,pl in d.items():
                for (pre,net,el,fl),x in ev.items():
                    for g in A:
                        if 9800<=(P[L]+s+pre-g)%10000<=9990:
                            k=(h+1,L,(el,fl)); t=s-g+net; q=new.setdefault(k,{})
                            if t not in q: q[t]=pl+((L,x[1],x[2],x[3],x[4],g),)
                            break # smallest amount given up for this event
        for k,d in new.items():
            top=max(d); st[k]={t:p for t,p in d.items() if t>top-3000}
            for t,p in d.items():
                if k[0] not in best or t>best[k[0]][0]: best[k[0]]=(t,p)
    return best
fam=(5,7,8,9,12,13,15,16,18)
sets=(('1. Kinds of events already seen: 2nd energizer, none or two ghosts at the first; levels 5, 7, 8 only',{L:((0,),(600,)) for L in (5,7,8)}),
('2. The same kinds, also on levels 9, 12, 13, 15, 16, 18 (seen there only without a wrong sum)',{L:((0,),(600,)) for L in fam}),
('3. Also four ghosts at the first energizer (no start in step known)',{L:((0,),(600,),(3000,)) for L in fam}),
('4. Also 3rd energizer after four and four, and 1st energizer (rare)',{L:((),(0,),(600,),(3000,),(3000,3000)) for L in fam}))
for nm,t in sets:
    print('\n'+nm); b=run(t,4)
    for h in sorted(b): print(f'  {h} hit(s): {b[h][0]:+d} -> {3333360+b[h][0]:,}'); [print(f'       level {L}: ghosts before {list(pr) or "no energizer"}, {f}, dots {a}-{z}, given up before {g}') for L,pr,f,a,z,g in b[h][1]]
