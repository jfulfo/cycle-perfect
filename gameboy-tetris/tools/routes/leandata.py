# turns the plan (graph.txt) into the tables the Lean checks read: build/routes/edges.txt, build/routes/cover.txt, build/routes/phases.txt
import subprocess,sys
F=17556; ND=16384; KZ=11
# rows.txt: "phi n dt" for the used edges, from build/graph
dt={}
for l in open("build/routes/rows.txt"):
    p,n,d=map(int,l.split()); dt[p,n]=d
head=open("build/routes/target.txt").read().split(); phiF,DF,T0=map(int,head)
plan={}
for l in open("build/routes/graph.txt"):
    D,p,a,b=map(int,l.split()); plan[D]=(p,a,b)
assert len(plan)==ND
E={}; C=[]
def edge(p,n):
    d=dt[p,n]; p2=(p-d)%F; k=(d+p2-p); assert k%F==0; q=k//F+KZ-n-1
    E[p,n]=(q,p2,4*d%65536); return p2
for D in range(ND):
    p,a,b=plan[D]; p1=edge(p,a); p2=edge(p1,b); assert p2==phiF and (D+dt[p,a]+dt[p1,b]-DF)%ND==0
keys=sorted(E); ix={k:i for i,k in enumerate(keys)}
open("build/routes/edges.txt","w").write("".join(f"{p} {n} {E[p,n][0]} {E[p,n][1]} {E[p,n][2]}\n" for p,n in keys))
with open("build/routes/cover.txt","w") as f:
    for i in range(ND):
        D=(i+T0)%ND; p,a,b=plan[D]; p1=(p-dt[p,a])%F; f.write(f"{ix[p,a]} {ix[p1,b]}\n")
firsts=sorted({p for p,_,_ in plan.values()})
open("build/routes/phases.txt","w").write(" ".join(map(str,firsts))+"\n")
rows=sorted({p for p,_ in keys}); print("edges",len(keys),"rows",len(rows),"first phases",firsts)
print("frames to replay for the edges:",sum(max(n for q,n in keys if q==p) for p in rows)+sum(E[k][0]+1 for k in keys))
