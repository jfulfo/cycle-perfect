import struct,sys
f=open(sys.argv[1],'rb'); prev=None; n=0; fr=0
def w(b,a): return struct.unpack_from('>H',b,a-0x8000)[0]
def s(v): return v-65536 if v>32767 else v
while True:
    b=f.read(0x3000)
    if len(b)<0x3000: break
    if prev:
        c0,c1=w(prev,0x828a),w(b,0x828a)
        if w(b,0x8012)==3 and w(b,0x8014)==8 and c1!=c0 and c1<1000:
            py,px=w(prev,0x8184),s(w(prev,0x8188))
            out=[]
            for i in range(7):
                a=0x8b00+32*i
                p=[w(prev,a+2*k) for k in range(16)]; q=[w(b,a+2*k) for k in range(16)]
                if p[0] and (q[0]==0 or abs(s((q[1]-p[1])&65535))>2000 or q[0]!=p[0]): out.append((i,[s(v) for v in p]))
            n+=1
            if n<=int(sys.argv[2]): print('frame',fr,'cars',c0,'->',c1,'player y',py,'x',px,'speed',w(prev,0x818c),out)
    prev=b; fr+=1
print(n)
