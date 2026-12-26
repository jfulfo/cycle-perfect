import re,collections
c=collections.Counter(); out=[]
for l in open('notes/tolerance_five.txt'):
    d=dict((int(a),int(b)) for a,b in re.findall(r'L(\d+) (\d+)(?= )',l.split(' end ')[0]+' ')); e=int(l.split()[-1]); co=l.split(':')[0]
    inc={9:d[10]-d[9],12:d[13]-d[12],15:d[16]-d[15],16:d[17]-d[16],18:e-d[18]}
    base={9:13400,12:15400,15:15400,16:17800,18:1660}
    g=[L for L in inc if inc[L]>base[L]+4000]; rest=[(L,inc[L]-base[L]-(9800 if L in g else 0)) for L in inc if inc[L]-base[L]-(9800 if L in g else 0)]
    c[len(g)]+=1; out.append(f'{co}: gains on levels {g}, other differences {rest}')
s='\n'.join(out)+'\nnumber of gains: '+str(dict(c)); print(s); open('notes/tolerance_five_read.txt','w').write(s+'\n')
