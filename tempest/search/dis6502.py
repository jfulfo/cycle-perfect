# the 13 program chips of the own ROM set as one memory (zip file: env ROMZIP, or tempest1.zip in this folder), opcode table, disassembler. usage: dis6502.py FROM TO (hex)
import zipfile,sys,os
z=zipfile.ZipFile(os.environ.get("ROMZIP","tempest1.zip")); mem=bytearray(65536)
for n,a in [("113.d1",0x9000),("114.e1",0x9800),("115.f1",0xa000),("116.h1",0xa800),("117.j1",0xb000),("118.k1",0xb800),("119.lm1",0xc000),("120.mn1",0xc800),("121.p1",0xd000),("122.r1",0xd800),("122.r1",0xf800),("123.np3",0x3000),("124.r3",0x3800)]:
    d=z.read("136002-"+n); mem[a:a+len(d)]=d
M="""BRK imp,ORA izx,KIL,SLO izx,NOP zp,ORA zp,ASL zp,SLO zp,PHP,ORA imm,ASL acc,ANC imm,NOP abs,ORA abs,ASL abs,SLO abs
BPL rel,ORA izy,KIL,SLO izy,NOP zpx,ORA zpx,ASL zpx,SLO zpx,CLC,ORA aby,NOP,SLO aby,NOP abx,ORA abx,ASL abx,SLO abx
JSR abs,AND izx,KIL,RLA izx,BIT zp,AND zp,ROL zp,RLA zp,PLP,AND imm,ROL acc,ANC imm,BIT abs,AND abs,ROL abs,RLA abs
BMI rel,AND izy,KIL,RLA izy,NOP zpx,AND zpx,ROL zpx,RLA zpx,SEC,AND aby,NOP,RLA aby,NOP abx,AND abx,ROL abx,RLA abx
RTI,EOR izx,KIL,SRE izx,NOP zp,EOR zp,LSR zp,SRE zp,PHA,EOR imm,LSR acc,ALR imm,JMP abs,EOR abs,LSR abs,SRE abs
BVC rel,EOR izy,KIL,SRE izy,NOP zpx,EOR zpx,LSR zpx,SRE zpx,CLI,EOR aby,NOP,SRE aby,NOP abx,EOR abx,LSR abx,SRE abx
RTS,ADC izx,KIL,RRA izx,NOP zp,ADC zp,ROR zp,RRA zp,PLA,ADC imm,ROR acc,ARR imm,JMP ind,ADC abs,ROR abs,RRA abs
BVS rel,ADC izy,KIL,RRA izy,NOP zpx,ADC zpx,ROR zpx,RRA zpx,SEI,ADC aby,NOP,RRA aby,NOP abx,ADC abx,ROR abx,RRA abx
NOP imm,STA izx,NOP imm,SAX izx,STY zp,STA zp,STX zp,SAX zp,DEY,NOP imm,TXA,XAA imm,STY abs,STA abs,STX abs,SAX abs
BCC rel,STA izy,KIL,AHX izy,STY zpx,STA zpx,STX zpy,SAX zpy,TYA,STA aby,TXS,TAS aby,SHY abx,STA abx,SHX aby,AHX aby
LDY imm,LDA izx,LDX imm,LAX izx,LDY zp,LDA zp,LDX zp,LAX zp,TAY,LDA imm,TAX,LAX imm,LDY abs,LDA abs,LDX abs,LAX abs
BCS rel,LDA izy,KIL,LAX izy,LDY zpx,LDA zpx,LDX zpy,LAX zpy,CLV,LDA aby,TSX,LAS aby,LDY abx,LDA abx,LDX aby,LAX aby
CPY imm,CMP izx,NOP imm,DCP izx,CPY zp,CMP zp,DEC zp,DCP zp,INY,CMP imm,DEX,AXS imm,CPY abs,CMP abs,DEC abs,DCP abs
BNE rel,CMP izy,KIL,DCP izy,NOP zpx,CMP zpx,DEC zpx,DCP zpx,CLD,CMP aby,NOP,DCP aby,NOP abx,CMP abx,DEC abx,DCP abx
CPX imm,SBC izx,NOP imm,ISC izx,CPX zp,SBC zp,INC zp,ISC zp,INX,SBC imm,NOP,SBC imm,CPX abs,SBC abs,INC abs,ISC abs
BEQ rel,SBC izy,KIL,ISC izy,NOP zpx,SBC zpx,INC zpx,ISC zpx,SED,SBC aby,NOP,ISC aby,NOP abx,SBC abx,INC abx,ISC abx"""
OPS=[]
for l in M.split("\n"):
    for t in l.split(","):
        p=t.split(); OPS.append((p[0],p[1] if len(p)>1 else "imp"))
LEN=dict(imp=1,acc=1,imm=2,zp=2,zpx=2,zpy=2,izx=2,izy=2,rel=2,abs=3,abx=3,aby=3,ind=3)
F=dict(imp="",acc="A",imm="#$%02X",zp="$%02X",zpx="$%02X,X",zpy="$%02X,Y",izx="($%02X,X)",izy="($%02X),Y",abs="$%04X",abx="$%04X,X",aby="$%04X,Y",ind="($%04X)",rel="$%04X")
def dis(a,m=mem):
    o,md=OPS[m[a]]; n=LEN[md]
    v=m[a+1&0xffff] if n==2 else (m[a+1&0xffff]|m[a+2&0xffff]<<8)
    if md=="rel": v=(a+2+(v^0x80)-0x80)&0xffff
    s=o+" "+(F[md]%v if n>1 else F[md]); return n," ".join("%02X"%m[a+i&0xffff] for i in range(n)),s
def show(a,b):
    while a<b:
        n,h,s=dis(a); print("%04X  %-8s  %s"%(a,h,s)); a+=n
if __name__=="__main__": show(int(sys.argv[1],16),int(sys.argv[2],16))
