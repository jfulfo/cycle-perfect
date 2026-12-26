import sys,struct,re
ram,plan,base=sys.argv[1],sys.argv[2],int(sys.argv[3])
f=open(ram,'rb')
s=lambda v:v-65536 if v>32767 else v
def rd(i):
    f.seek(i*0x3000); b=f.read(0x3000); return lambda a:struct.unpack_from('>H',b,a-0x8000)[0]
L=[l for l in open(plan) if re.match(r'\d+ ',l)]
n=0
for i,l in enumerate(L):
    a,b=l.split('|'); t=b.split(); w=rd(base+i)
    mine=(int(t[0],16),int(t[1]),int(t[3]),int(t[5]),int(t[7])); m=(w(0x8184),s(w(0x8188)),s(w(0x825c)),s(w(0x8218)),w(0x8258))
    if mine!=m:
        n+=1
        if n<8: print('tick',i,'input',a.split()[1:],'model y x ang eff spd',mine,'MAME',m,'801a %04x 8008 %04x 800a %04x'%(w(0x801a),w(0x8008),w(0x800a)))
        if n==1:
            for j in range(i-3,i+1):
                v=rd(base+j); print('   before',j,L[j].split('|')[0],'spd',v(0x8258),'801a %04x'%v(0x801a))
print('ticks',len(L),'different',n)
