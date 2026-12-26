import sys,glob,collections
F={1:100,2:300,3:500,4:500,5:700,6:700,7:1000,8:1000,9:2000,10:2000,11:3000,12:3000}
rows=[]
for f in glob.glob(sys.argv[1]):
    for l in open(f):
        a=l.split()
        if len(a)<9 or a[8]=='0': continue
        L,nm,N,s0,P,d,en,T,D=int(a[0]),a[1],*map(int,a[2:9])
        if D not in(250,50,10050): continue
        fr=F.get(L,5000); x=P-d*10-40*en; fe=0
        if L==13 or L>=9:
            if x>=fr: fe=1; x-=fr
        else:
            fe=1 if d>=70 and x%200 else 0
            if fe: x-=fr
        lost=en*3000-x+(fr if d>=78 and not fe else 0)
        m=s0%10000; give=0 if m>=9800 else m+10 if m<3500 else None
        if m>=9800 or give is not None:
            net=9800-lost-(give or 0)
            rows.append((net,L,N,d,en,x,fe,s0,T,give or 0,nm))
B=[0,152,235,282,370]
ag=collections.defaultdict(list)
for r in rows:
    if r[0]<=0: continue
    ag[r[1:8]+(r[9],r[0])].append(r[8])
o=[]
for k,t in ag.items():
    t=[x for x in t if 49000<x<51500]
    if not t: continue
    g=[x+b for x in t for b in (B if k[1]%6==0 else [0])]
    miss=min(max(0,50663-x) if x<50681 else max(0,x-50700) for x in g)
    o.append((miss,k,len(t),min(t),max(t)))
o.sort(key=lambda z:(z[0]>60,-z[1][-1] if z[0]<=60 else z[0]))
for z in o[:int(sys.argv[2])]: print('miss',z[0],'L%d n%d d%d en%d gh%d fr%d before %d give %d net %d'%z[1],'plays',z[2],'T',z[3],z[4])
