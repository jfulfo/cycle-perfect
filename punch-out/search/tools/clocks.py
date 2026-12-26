#!/usr/bin/env python3
# clock at the last knockdown of each fight, inner clock and drawn digits (bank 7 $859D: the last two digits come from the high four bits of the hundredths). usage: clocks.py RAM...
import sys
N="Joe Kaiser Honda1 Don1 Hippo Tiger Bull1 Honda2 Soda Bull2 Don2 Sandman Macho Tyson".split()
DR=[0,25,48,61,82,97,99]
R=[]
for fn in sys.argv[1:]:
    d=open(fn,'rb').read(); o={}; ph=0; pf=-1
    for i in range(len(d)//2050):
        r=d[2050*i:2050*i+1024]
        if r[0]==1 and r[1]<14:
            if r[1]==pf and ph and not r[0x398]:
                s=r[0x302]*60+r[0x304]*10+r[0x305]; o[r[1]]=(i+1,s*100+r[0x306]+r[0x307]/256,s*100+DR[r[0x306]>>4])
            ph=r[0x398]; pf=r[1]
    R.append(o)
for k in range(14): print('%-8s'%N[k],'   '.join('%6d %7.2f drawn %6.2f'%(o[k][0],o[k][1]/100,o[k][2]/100) for o in R if k in o))
for o in R: print('sum inner %.2f drawn %.2f over %d fights'%(sum(x[1] for x in o.values())/100,sum(x[2] for x in o.values())/100,len(o)))
