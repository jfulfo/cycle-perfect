from stage import *
def w(a): return mem[a]|mem[a+1]<<8
def ch(c): return w(0x31e4+2*(0 if c==' ' else 1+int(c) if c.isdigit() else 11+ord(c)-65))
def vctr(dx,dy,i): return [dy&0x1fff,(i<<13)|(dx&0x1fff)]
def text(s,y,scale,color,cw):
    wd=[0x8040,0x7100]; n=len(s)
    wd+=vctr(-(n*cw)//2,y,0); wd+=[0x60c0, 0x6800|color, 0x7000|scale]; wd+=[ch(c) for c in s]; return wd
def build(lines):
    dl=[]
    for l in lines: dl+=text(*l)
    dl+=[0x8040,0x2020]
    d=b''.join(bytes([x&255,x>>8]) for x in dl)
    src="""s: LDA #0
 STA $53
 LDX #%d
c: LDA d-1,X
 STA $1FFF,X
 DEX
 BNE c
l: LDA #0
 STA $53
 BEQ l
d: .BYTE %s"""%(len(d),",".join(str(x) for x in d))
    p,_=asm(src,0x500); org=0x600-len(p); p,_=asm(src,org); assert len(p)<=256; return org,p
if __name__=="__main__":
    org,p=build([("THIS TEXT IS NOT",120,0,5,24),("IN THE GAME",40,0,1,24)]); print(hex(org),len(p),p.hex(' '))
