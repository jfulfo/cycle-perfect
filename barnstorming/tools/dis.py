# recursive-descent 6502 disassembler; sst2txt.py uses its table of opcodes. Do not share its output: it is the program of your ROM.
import sys
rom=open(sys.argv[1],'rb').read(); B=0xF000
ops={}
def d(s):
    for l in s.split('\n'):
        f=l.split()
        for i in range(1,len(f)):
            m,o=f[i].split(':'); ops[int(o,16)]=(f[0],m)
d("""ADC imm:69 zp:65 zpx:75 abs:6D abx:7D aby:79 izx:61 izy:71
AND imm:29 zp:25 zpx:35 abs:2D abx:3D aby:39 izx:21 izy:31
ASL acc:0A zp:06 zpx:16 abs:0E abx:1E
BIT zp:24 abs:2C
CMP imm:C9 zp:C5 zpx:D5 abs:CD abx:DD aby:D9 izx:C1 izy:D1
CPX imm:E0 zp:E4 abs:EC
CPY imm:C0 zp:C4 abs:CC
DEC zp:C6 zpx:D6 abs:CE abx:DE
EOR imm:49 zp:45 zpx:55 abs:4D abx:5D aby:59 izx:41 izy:51
INC zp:E6 zpx:F6 abs:EE abx:FE
JMP abs:4C ind:6C
JSR abs:20
LDA imm:A9 zp:A5 zpx:B5 abs:AD abx:BD aby:B9 izx:A1 izy:B1
LDX imm:A2 zp:A6 zpy:B6 abs:AE aby:BE
LDY imm:A0 zp:A4 zpx:B4 abs:AC abx:BC
LSR acc:4A zp:46 zpx:56 abs:4E abx:5E
ORA imm:09 zp:05 zpx:15 abs:0D abx:1D aby:19 izx:01 izy:11
ROL acc:2A zp:26 zpx:36 abs:2E abx:3E
ROR acc:6A zp:66 zpx:76 abs:6E abx:7E
SBC imm:E9 zp:E5 zpx:F5 abs:ED abx:FD aby:F9 izx:E1 izy:F1
STA zp:85 zpx:95 abs:8D abx:9D aby:99 izx:81 izy:91
STX zp:86 zpy:96 abs:8E
STY zp:84 zpx:94 abs:8C
BPL rel:10
BMI rel:30
BVC rel:50
BVS rel:70
BCC rel:90
BCS rel:B0
BNE rel:D0
BEQ rel:F0
CLC i:18
SEC i:38
CLI i:58
SEI i:78
CLV i:B8
CLD i:D8
SED i:F8
TAX i:AA
TXA i:8A
TAY i:A8
TYA i:98
TSX i:BA
TXS i:9A
PHA i:48
PLA i:68
PHP i:08
PLP i:28
DEX i:CA
DEY i:88
INX i:E8
INY i:C8
NOP i:EA
RTS i:60
RTI i:40
BRK i:00""")
ln=dict(i=1,acc=1,imm=2,zp=2,zpx=2,zpy=2,izx=2,izy=2,rel=2,abs=3,abx=3,aby=3,ind=3)
W="VSYNC VBLANK WSYNC RSYNC NUSIZ0 NUSIZ1 COLUP0 COLUP1 COLUPF COLUBK CTRLPF REFP0 REFP1 PF0 PF1 PF2 RESP0 RESP1 RESM0 RESM1 RESBL AUDC0 AUDC1 AUDF0 AUDF1 AUDV0 AUDV1 GRP0 GRP1 ENAM0 ENAM1 ENABL HMP0 HMP1 HMM0 HMM1 HMBL VDELP0 VDELP1 VDELBL RESMP0 RESMP1 HMOVE HMCLR CXCLR".split()
R="CXM0P CXM1P CXP0FB CXP1FB CXM0FB CXM1FB CXBLPF CXPPMM INPT0 INPT1 INPT2 INPT3 INPT4 INPT5".split()
IO={0x280:'SWCHA',0x281:'SWACNT',0x282:'SWCHB',0x283:'SWBCNT',0x284:'INTIM',0x294:'TIM1T',0x295:'TIM8T',0x296:'TIM64T',0x297:'T1024T'}
def nm(a,op):
    if a<0x80:
        if op.startswith('ST'): return W[a&63] if (a&63)<len(W) else '$%02X'%a
        return R[a&15] if (a&15)<14 else '$%02X'%a
    if a<0x100: return 'r%02X'%a
    return IO.get(a,'$%04X'%a)
e=[rom[0xffc]|rom[0xffd]<<8]+[int(x,16) for x in sys.argv[2:]]
code={};lab=set(e);tab=set()
st=list(e)
while st:
    pc=st.pop()
    while True:
        if pc in code or not (0xF000<=pc|0xF000): break
        pc|=0xF000
        o=rom[pc-B]
        if o not in ops: code[pc]=(1,'??? %02X'%o); break
        op,m=ops[o]; n=ln[m]
        b=[rom[(pc-B+i)&0xfff] for i in range(n)]
        v=b[1] if n==2 else (b[1]|b[2]<<8 if n==3 else 0)
        t={'i':'','acc':'A','imm':'#$%02X'%v}.get(m)
        if m=='rel':
            v=pc+2+(v-256 if v>127 else v); t='L%04X'%v; lab.add(v); st.append(v)
        elif t is None:
            if v>=0x1000 and op not in('JMP','JSR'): tab.add(v|0xF000)
            t={'zp':'%s','abs':'%s','zpx':'%s,X','zpy':'%s,Y','abx':'%s,X','aby':'%s,Y','izx':'(%s,X)','izy':'(%s),Y','ind':'(%s)'}[m]%nm(v,op)
        if op in('JMP','JSR') and m=='abs': v|=0xF000; lab.add(v); st.append(v); t='L%04X'%v
        code[pc]=(n,'%s %s'%(op,t))
        pc+=n
        if op in('JMP','RTS','RTI','BRK'): break
pc=B
while pc<B+4096:
    if pc in code:
        print(('L%04X:'%pc if pc in lab else ''.ljust(6)),'%04X'%pc,code[pc][1]); pc+=code[pc][0]
    else:
        s=pc;b=[]
        while pc<B+4096 and pc not in code and len(b)<16 and (pc==s or pc not in tab): b.append(rom[pc-B]);pc+=1
        print('  T%04X'%s if s in tab else '   %04X'%s,'.b',' '.join('%02X'%x for x in b))
