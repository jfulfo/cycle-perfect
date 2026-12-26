import sys,re,collections
d=collections.defaultdict(dict)
for f in sys.argv[1:]:
    for l in open(f):
        m=re.match(r'L(\d+) (\S+) s(\d+) \|.*?\| best (\d+) \|(.*)',l)
        if m:
            t=re.search(r'last dot frame (\d+)',m[5]); d[m[2]].setdefault(int(m[1]),[]).append(int(t[1]) if t else 6000)
for n,x in sorted(d.items(),key=lambda q:sum(sum(v)/len(v) for v in q[1].values())/len(q[1])):
    print(n,len(x),'mean %.0f'%(sum(sum(v)/len(v) for v in x.values())/len(x)),' '.join('%d:%s'%(l,'/'.join(map(str,v))) for l,v in sorted(x.items())))
