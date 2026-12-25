#!/usr/bin/env python3
"""Checksums of a finished whole-fight search that do not depend on the order in which the threads finished: every file is cut into its records, hits inside a list are sorted, each record
is hashed, the sorted hashes are hashed. No content of the lists is printed. usage: checksums.py OUTBASE [> file]     two searches: diff the outputs"""
import sys,re,struct,hashlib,glob,os
O=sys.argv[1]; K=[]; [K.extend(range(int(a,16),int(b,16)+1)) for a,b in re.findall(r'R\((0x[0-9A-Fa-f]+),(0x[0-9A-Fa-f]+)\)',open('src/key.hpp').read())]
KN=len(K); K1=KN+1; K3=KN+3; H=lambda b: hashlib.sha256(b).digest()
def fixed(f,w):
    S=set(); n=0
    with open(f,'rb') as g:
        while True:
            b=g.read(w)
            if len(b)<w: break
            S.add(H(b)); n+=1
    return n,S
def lists(f):
    d=open(f,'rb').read(); p=0; S=set(); n=0
    while p+K3+20<=len(d):
        c=struct.unpack_from('<3i',d,p+K3)[2]; q=p+K3+20; e=q+c*(8+K1)
        if e>len(d): break
        S.add(H(d[p:q]+b''.join(sorted(d[i:i+8+K1] for i in range(q,e,8+K1))))); n+=1; p=e
    return n,S
for f in sorted(glob.glob(O+'.*')):
    x=f[len(O)+1:]
    if x in ('m','mx'): n,S=fixed(f,K3+24)
    elif x=='kd': n,S=fixed(f,2051)
    elif x=='rs': n,S=fixed(f,KN+4)
    elif re.fullmatch(r'(start|p|a|x)(\.\d+)?',x): n,S=lists(f)
    else: continue
    print('%-8s records %7d different %7d sha256 %s'%(x,n,len(S),hashlib.sha256(b''.join(sorted(S))).hexdigest()))
print('result  ',[l.strip() for l in open(O+'.log') if l.startswith(('NO END','RESULT'))])
