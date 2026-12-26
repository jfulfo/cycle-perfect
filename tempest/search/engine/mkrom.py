# rom.bin and prom.bin for an emulator from the own ROM set. usage: mkrom.py tempest1.zip FOLDER
import zipfile,sys
z=zipfile.ZipFile(sys.argv[1]); mem=bytearray(65536)
for n,a in [("113.d1",0x9000),("114.e1",0x9800),("115.f1",0xa000),("116.h1",0xa800),("117.j1",0xb000),("118.k1",0xb800),("119.lm1",0xc000),("120.mn1",0xc800),("121.p1",0xd000),("122.r1",0xd800),("122.r1",0xf800),("123.np3",0x3000),("124.r3",0x3800)]:
    d=z.read("136002-"+n); mem[a:a+len(d)]=d
open(sys.argv[2]+"/rom.bin","wb").write(mem); open(sys.argv[2]+"/prom.bin","wb").write(z.read("136002-125.d7"))
