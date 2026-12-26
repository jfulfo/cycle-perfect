#!/usr/bin/env python3
"""The published fight against the final lists of tools/fight3.py: every hit must be in the lists of the class of the state before it, with the same frames, damage and class after it;
after a knockdown the state in which the fight goes on must be a known end of a count. Crossing 1:30 uses the crossing lists. usage: inset3.py OUTBASE KEYS [byte: control]"""
import sys,collections
src=open('tools/fight3.py').read(); a=sys.argv[1:]; sys.argv=['fight3.py',a[0],'2382','14','1']; exec(src[:src.index("N={START}; rnd=0;")].replace("subprocess.run","sys.exit"))
d=open(O+'.rs','rb').read(); w=KN+4; RS=({0:set(),1:set()},{0:set(),1:set()})
for i in range(0,len(d),w): RS[d[i+1]][d[i]].add(bytes([d[i]])+d[i+2:i+2+KN])
J=K.index(0x3D); st=next(iter(load(O+'.start')))[:K1]; d=open(a[1],'rb').read(); w=16+KN; T=[]
for i in range(len(d)//w):
    k=bytearray(d[i*w+16:(i+1)*w]); k[J]=st[1+J]
    if len(a)>2: k[int(a[2])]^=1
    T.append((struct.unpack_from('<4i',d,i*w),bytes(k)))
C=lambda k:CLS.get(k,k); t0,k0,down,ok,bad=3,st,False,0,[]; h0=96
for (c,h,kd,fl),k in T:
    y=bytes([1 if c>=EV else 0])+k
    if down:
        if fl&2 and fl&1 and h>0:
            down=False; h0=h; t0,k0=c,y
            if y in RS[0][y[0]]: ok+=1; print('%d: goes on with %d, known end of a count'%(c,h))
            else: bad.append(c); print('%d: goes on, NOT known'%c)
        continue
    if h>=h0: continue
    if k0[0]: E=[(C(k0)+INV,P)]
    elif c<EV: E=[(C(k0)+INV,A),(C(k0)+INV,P)]
    else: q=(k0 if EV-t0<=MF else C(k0))+struct.pack('<H',EV-t0); E=[(XC.get(q,q),X)]
    f=False
    for kk,D in E:
        if kk in D: f|=any(dt==c-t0 and (dm==h0-h and z==C(y) or h==0 and dm>=h0-h) for dt,dm,z in D[kk][1])
    print('%d: %d -> %d %s%s'%(c,h0,h,'in the lists' if f else 'NOT IN THE LISTS','' if c<EV else ' (after 1:30)')); ok+=f; bad+=[] if f else [c]; t0,k0,h0=c,y,h
    if h==0:
        down=True
        if kd>=3: break
print('steps found %d, not found %d %s'%(ok,len(bad),bad[:5]))
print('largest damage in any list:',max(dm for E in (P,A,X) for v in E.values() for _,dm,_ in v[1]))
