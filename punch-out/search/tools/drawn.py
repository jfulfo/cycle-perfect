#!/usr/bin/env python3
"""Clock frame of the last knockdown -> time drawn on the result screen, and the latest clock frame with a lower one.
READ (bank 7 $859D, table $85BB): the two last digits come from the high nibble of the hundredths $0306 only: 0-15 .00, 16-31 .25, 32-47 .48, 48-63 .61, 64-79 .82, 80-95 .97, 96-99 .99.
Real hits of the published run are read from local/tas/all.ram ($0302-$0306 in the picture of the last knockdown)."""
E=['.00','.25','.48','.61','.82','.97','.99']
f=open('local/tas/all.ram','rb').read(); N=len(f)//2050; NM="Joe Kaiser Honda1 Don1 Hippo Tiger Bull1 Honda2 Soda Bull2 Don2 Sandman Macho Tyson".split()
A=lambda i,a:f[i*2050+a]; last={}
for i in range(1,N):
    if A(i,0)==1 and A(i,0x398)==0 and A(i-1,0x398) and A(i,1)==A(i-1,1): last[A(i,1)]=i
for F,i in sorted(last.items()):
    INC=A(i,0x308)<<8|A(i,0x309); cv=((A(i,0x302)*60+A(i,0x304)*10+A(i,0x305))*100+A(i,0x306))*256+A(i,0x307); c=cv>>8; n=0; v=cv
    def d(v): h=v>>8; return h//100,(h%100)>>4
    while d(v)>=d(cv): v-=INC; n+=1
    print('%-8s last knockdown clock %d.%02d drawn %d:%02d%s | %d clock frames earlier: %d:%02d%s'%(NM[F],c//100,c%100,c//6000,c//100%60,E[d(cv)[1]],n,d(v)[0]//60,d(v)[0]%60,E[d(v)[1]]))
