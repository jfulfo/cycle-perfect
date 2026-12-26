# Best use of the known event (energizer after 82 dots and the first fruit, one life lost) on several levels of one game. Exact dynamic program over the score mod 10,000.
# Sacrifices allowed: leave 1-4 ghosts at any energizer (losses 1600, 2400, 2800, 3000) and leave a fruit. Everything else perfect.
# G: ghosts that can still be eaten after the event, measured (src/after_event.c). Level 256: 6,760 with 6 lives, 90 less per life lost.
import itertools
FV=[0,100,300,500,500,700,700,1000,1000,2000,2000,3000,3000]+[5000]*7
BLUE=set(range(1,17))|{18}
# Levels 6, 10 and 14 are left out: there the event is about 336 cycles too early for the coins (multi/tstat.c). ALL=1 in the environment puts them back.
import os
G={5:1200,6:2800,7:1200,8:1200,9:400,10:2800,11:1200,12:400,13:400,14:1200,15:400,16:400,18:400}
def sac(ne,nf,fv):
    s={0:''}
    for _ in range(ne):
        t=dict(s)
        for a,p in s.items():
            for d,k in ((1600,'3 ghosts'),(2400,'2 ghosts'),(2800,'1 ghost'),(3000,'no ghost')): t.setdefault(a+d,p+f' [{k} at one energizer]')
        s=t
    for _ in range(nf):
        t=dict(s)
        for a,p in s.items(): t.setdefault(a+fv,p+' [no fruit]')
        s=t
    return s
if not os.getenv('ALL'):
    for L in (6,10,14): del G[L]
st={(0,0):(0,[])}   # (events, score mod 10000) -> (score, plan)
for L in range(1,19):
    fv=FV[L]; base=2600+2*fv; bl=L in BLUE; full=base+(12000 if bl else 0); new={}
    def put(k,v):
        if k not in new or new[k][0]<v[0]: new[k]=v
    s1=sac(4 if bl else 0,2,fv); s2=sac(3,1,fv)
    for (e,_),(sc,pl) in st.items():
        for a,p in s1.items():
            v=sc+full-a; put((e,v%10000),(v,pl+([f'L{L} give up {a}:{p}'] if a else [])))
        if L in G and e<5 and 9800<=(sc+820+fv)%10000<=9990:
            for a,p in s2.items():
                v=sc+full-3050+10050+G[L]-a; put((e+1,v%10000),(v,pl+[f'L{L} EVENT (starts at {sc})'+(f' give up {a}:{p}' if a else '')]))
    st=new
rest=237*12600
for e in range(6):
    b=max((v for (k,_),v in st.items() if k==e),key=lambda x:x[0],default=None)
    if b: print(e,'events: final',b[0]+rest+6760-90*e,'|','; '.join(b[1]))
