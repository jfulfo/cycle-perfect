import sys,struct
f=open(sys.argv[1],'rb'); A=[int(x,16) for x in sys.argv[3:]]; f.seek(int(sys.argv[2])*0x3000); last=None;t=0
while True:
    b=f.read(0x3000)
    if len(b)<0x3000: break
    w=lambda a:struct.unpack_from('>H',b,a-0x8000)[0]
    v=[w(a) for a in A]
    if v!=last: print(t,w(0x8014),[hex(x) for x in v]); last=v
    t+=1
