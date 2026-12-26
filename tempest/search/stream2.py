# streams for the stage 2 loader written by the shots: 92: ASL $4E/BCC 92/BCS 9E; 9E: LDA $50/STA $B9,X/INX/STY $53/BCS 92. X starts at $9C, so stores go to $55 upwards; j leftover button edges are stored first.
from stage import *
from payload_text import build
def fast_at(org,start):
    s,_=asm("""l: LDA $07
w: CMP $07
 BEQ w
 LDA $4C
 ASL
 EOR $52
 AND #$F0
 EOR $52
 CMP $55
 STA $55
 BNE l
 CMP $54
 BEQ l
 STA $54
 EOR p+1
p: STA %d
 LSR $53
 INC p+1
 BNE l
 JMP %d"""%(start-2,start),org); return s
def make(o,p,name):
    assert o+len(p)==0x600
    raw=[b^((o+i)&255) for i,b in enumerate(p)]
    assert all(a!=b for a,b in zip(raw,raw[1:])),"equal neighbours"
    for j in range(0,6):
        org=0x55+j; code=list(fast_at(org,o)); mem_={0x82:0x84,0x83:0x53,0x84:0xb0,0x85:0x0c,0x92:0x06,0x93:0x4e,0x94:0x90,0x95:0xfc,0x96:0xb0,0x97:(org-0x98)&255}
        l1=[]; 
        for a in range(org,0x98): l1.append(code[a-org] if a-org<len(code) else mem_.get(a,l1[-1]))
        l1.append(l1[-1])   # one more press takes the changed branch
        open("%s%d.txt"%(name,j),"w").write("ORG %02X\nL1 %s\nL2 %s\n"%(org," ".join("%02X"%x for x in l1)," ".join("%02X"%x for x in raw)))
if __name__=="__main__":
    o,p=build([("THIS TEXT IS NOT",120,0,5,24),("IN THE GAME",40,0,1,24)]); make(o,p,"st"); print(hex(o),len(p))
