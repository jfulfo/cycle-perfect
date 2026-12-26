# Ideal lap: constant top speed, always at the inside edge of the road (|x| = X), no skid, no cars.
# Shows how much room the time bonus has. Reads the curve table from the user's ROM; prints numbers only. ideal.py FOLDER_OF_SET_poleposa1
R=__import__('sys').argv[1]+'/'
a=open(R+'136014-101.3l','rb').read(); b=open(R+'136014-102.4l','rb').read()
d=bytes(x for p in zip(b,a) for x in p)
c=[x-256 if x>127 else x for x in d[0x36e0:0x37e0]]
def lap(v,X):
    y=0; t=0; sc=0
    while y<65536*65536:
        k=abs(c[y>>24]); s=v*65536+ v*((k*X)>>7)
        s=max(0,min(s, 280*65536+65535))
        sc+=(s>>1)//0x4300; y+=s>>3; t+=1
    return t,sc/100
for v in (244,248,250,251,252,255):
    for X in (0,0x3000,0x4c00):
        t,s=lap(v,X); print(v,hex(X),'ticks',t,'game seconds %.2f'%(t/40),'points',s)
