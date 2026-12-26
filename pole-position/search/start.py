import struct,sys
f=open(sys.argv[1],'rb'); i=0; last=None; start=-99
while True:
    b=f.read(0x3000)
    if len(b)<0x3000: break
    w=lambda a:struct.unpack_from('>H',b,a-0x8000)[0]; s=lambda v:v-65536 if v>32767 else v
    if w(0x8014)==8 and last==7: start=i
    if w(0x8014)==8 and i in (start,start+1):
        print('race start frame',i,'y',hex(w(0x8184)),'x',s(w(0x8188)),'ang',s(w(0x825c)),'rnd',hex(w(0x8898)),'slots',w(0x8840),'grid 81fa',w(0x81fa),'start',s(w(0x8294)),[(hex(w(0x8b00+32*k)),s((w(0x8b02+32*k)-w(0x8184))&65535),s(w(0x8b06+32*k)),w(0x8b0e+32*k),hex(w(0x8b12+32*k))) for k in range(7)])
    last=w(0x8014); i+=1
