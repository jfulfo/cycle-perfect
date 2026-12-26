# gen.py ROMBIN PCLIST OUT.h : translates the program of the game to C, block by block for run() in core.h (macros and events are there). PCLIST: addresses that a run executed (pclist.c). The output is made from the game: never pass it on.
import sys
rom=open(sys.argv[1],"rb").read(); seed=sorted(set(int(x,16) for x in open(sys.argv[2]).read().split()))
M={}
def add(op,**k):
    for md,c in k.items(): M[c]=(op,md)
for op,l in dict(ORA=(9,5,0x15,0xd,0x1d,0x19,1,0x11),AND=(0x29,0x25,0x35,0x2d,0x3d,0x39,0x21,0x31),EOR=(0x49,0x45,0x55,0x4d,0x5d,0x59,0x41,0x51),ADC=(0x69,0x65,0x75,0x6d,0x7d,0x79,0x61,0x71),
  SBC=(0xe9,0xe5,0xf5,0xed,0xfd,0xf9,0xe1,0xf1),CMP=(0xc9,0xc5,0xd5,0xcd,0xdd,0xd9,0xc1,0xd1),LDA=(0xa9,0xa5,0xb5,0xad,0xbd,0xb9,0xa1,0xb1)).items():
    add(op,**dict(zip(("imm","zp","zpx","ab","abx","aby","izx","izy"),l)))
add("LDX",imm=0xa2,zp=0xa6,zpy=0xb6,ab=0xae,aby=0xbe); add("LDY",imm=0xa0,zp=0xa4,zpx=0xb4,ab=0xac,abx=0xbc)
add("CPX",imm=0xe0,zp=0xe4,ab=0xec); add("CPY",imm=0xc0,zp=0xc4,ab=0xcc); add("BIT",zp=0x24,ab=0x2c)
add("STA",zp=0x85,zpx=0x95,ab=0x8d,abx=0x9d,aby=0x99,izx=0x81,izy=0x91); add("STX",zp=0x86,zpy=0x96,ab=0x8e); add("STY",zp=0x84,zpx=0x94,ab=0x8c)
for op,l in dict(ASL=(6,0x16,0xe,0x1e),LSR=(0x46,0x56,0x4e,0x5e),ROL=(0x26,0x36,0x2e,0x3e),ROR=(0x66,0x76,0x6e,0x7e),INC=(0xe6,0xf6,0xee,0xfe),DEC=(0xc6,0xd6,0xce,0xde)).items(): add(op,**dict(zip(("zp","zpx","ab","abx"),l)))
for op,c in dict(ASL=0xa,LSR=0x4a,ROL=0x2a,ROR=0x6a).items(): M[c]=(op,"acc")
for op,c in dict(TAX=0xaa,TXA=0x8a,TAY=0xa8,TYA=0x98,TSX=0xba,TXS=0x9a,INX=0xe8,DEX=0xca,INY=0xc8,DEY=0x88,CLC=0x18,SEC=0x38,CLV=0xb8,CLD=0xd8,SED=0xf8,SEI=0x78,NOP=0xea,PHA=0x48,PHP=0x08,PLA=0x68,
  CLI=0x58,PLP=0x28,RTI=0x40,RTS=0x60,BRK=0).items(): M[c]=(op,"imp")
for op,c in dict(BPL=0x10,BMI=0x30,BVC=0x50,BVS=0x70,BCC=0x90,BCS=0xb0,BNE=0xd0,BEQ=0xf0).items(): M[c]=(op,"rel")
M[0x4c]=("JMP","jab"); M[0x6c]=("JMP","jind"); M[0x20]=("JSR","jab")
L=dict(imm=2,zp=2,zpx=2,zpy=2,izx=2,izy=2,ab=3,abx=3,aby=3,acc=1,imp=1,rel=2,jab=3,jind=3)
def inrom(a): return 0x9000<=a<0xe000
def dec(a):
    o=M.get(rom[a]); 
    if not o: return None
    n=L[o[1]]; v=rom[a+1] if n==2 else rom[a+1]|rom[a+2]<<8 if n==3 else 0
    if o[1]=="rel": v=(a+2+(v^0x80)-0x80)&0xffff
    return o[0],o[1],n,v
INTERP={"CLI","PLP","RTI","BRK"}
def isio(a): return a>=0x800 and not 0x2000<=a<0x4000 and not a>=0x9000 or a==0xae1f
def interp(a):
    d=dec(a)
    if not d or d[0] in INTERP or (d[0],d[1])==("JMP","jind"): return True
    if d[1]=="ab" and (isio(d[3]) or (d[0] in("STA","STX","STY","INC","DEC","ASL","LSR","ROL","ROR") and d[3]>=0x3000)): return True
    return False
code=set(); st=[a for a in seed if inrom(a)]; heads=set()
while st:
    a=st.pop()
    if a in code or not inrom(a): continue
    d=dec(a)
    if not d: continue
    code.add(a); op,md,n,v=d
    if op in("RTS","RTI","BRK") or md=="jind": continue
    if md=="rel": st+= [v,a+n]; heads|={v,a+n}; continue
    if op=="JMP": st.append(v); heads.add(v); continue
    if op=="JSR": st+=[v,a+n]; heads|={v,a+n}; continue
    st.append(a+n)
    if interp(a): heads.add(a+n)
prev={a+dec(a)[2] for a in code if not interp(a) and dec(a)[0] not in("RTS","JMP","JSR","BRK","RTI")}
heads={a for a in code if a in heads or a not in prev}
def NZ(r): return "NZ(%s);"%r
IMP=dict(TAX="g.x=g.a; NZ(g.x);",TXA="g.a=g.x; NZ(g.a);",TAY="g.y=g.a; NZ(g.y);",TYA="g.a=g.y; NZ(g.a);",TSX="g.x=g.s; NZ(g.x);",TXS="g.s=g.x;",INX="g.x++; NZ(g.x);",DEX="g.x--; NZ(g.x);",INY="g.y++; NZ(g.y);",DEY="g.y--; NZ(g.y);",
 CLC="g.cf=0;",SEC="g.cf=1;",CLV="g.vf=0;",CLD="g.df=0;",SED="g.df=1;",SEI="g.i=1;",NOP="")
USE=dict(ORA="g.a|=v; NZ(g.a);",AND="g.a&=v; NZ(g.a);",EOR="g.a^=v; NZ(g.a);",ADC="adc(&g,v);",SBC="sbc(&g,v);",CMP="CMPR(g.a,v);",CPX="CMPR(g.x,v);",CPY="CMPR(g.y,v);",LDA="g.a=v; NZ(v);",LDX="g.x=v; NZ(v);",LDY="g.y=v; NZ(v);",BIT="BIT_")
MOD=dict(ASL="ASL;",LSR="LSR;",ROL="ROL;",ROR="ROR;",INC="v++; NZ(v);",DEC="v--; NZ(v);")
COND=dict(BPL="!(g.n&0x80)",BMI="g.n&0x80",BVC="!g.vf",BVS="g.vf",BCC="!g.cf",BCS="g.cf",BNE="g.z",BEQ="!g.z")
def go(t): return "goto L%04X;"%t if t in heads and not interp(t) else "{ pc=0x%04X; goto interp; }"%t
def stmt(a): # returns (text, maxcycles, ends)
    op,md,n,v=dec(a); bail="{ pc=0x%04X; goto interp; }"%a
    if md=="imp":
        if op in IMP: return IMP[op]+" c+=2;",2,False
        if op=="PHA": return "s->ram[0x100|g.s]=g.a; g.s--; c+=3;",3,False
        if op=="PHP": return "s->ram[0x100|g.s]=getp(&g); g.s--; c+=3;",3,False
        if op=="PLA": return "g.s++; g.a=s->ram[0x100|g.s]; NZ(g.a); c+=4;",4,False
        if op=="RTS": return "{ u32 t=(s->ram[0x100|(u8)(g.s+1)]|s->ram[0x100|(u8)(g.s+2)]<<8)+1; if(t==0xae1f) %s g.s+=2; pc=t; c+=6; goto disp; }"%bail,6,True
    if md=="acc": return "{ u8 v=g.a; %s g.a=v; } c+=2;"%MOD[op],2,False
    if md=="rel":
        x=3+(((a+2)^v)>>8!=0); t="c+=%d; "%x
        if a==0xc7ab and v==0xc7a7: t+="if(s->ram[0x53]<9 && c+17<=s->ev){ u64 k=(s->ev-c-9)/8; c+=8*k; u8 v=s->ram[0x53]; g.a=v; CMPR(v,9); } "
        return "if(%s){ %s%s } c+=2;"%(COND[op],t,go(v)),x,False
    if op=="JMP": return "c+=3; "+go(v),3,True
    if op=="JSR": r=a+2; return "s->ram[0x100|g.s]=0x%02X; g.s--; s->ram[0x100|g.s]=0x%02X; g.s--; c+=6; %s"%(r>>8,r&255,go(v)),6,True
    if md=="imm": return "{ const u8 v=0x%02X; %s } c+=2;"%(v,USE[op]),2,False
    wr=op in("STA","STX","STY"); rmw=op in MOD; pre=""; cyc=0; reg=dict(STA="g.a",STX="g.x",STY="g.y").get(op)
    if md=="zp": loc="s->ram[0x%02X]"%v; cyc=5 if rmw else 3
    elif md in("zpx","zpy"): loc="s->ram[(u8)(0x%02X+g.%s)]"%(v,md[2]); cyc=6 if rmw else 4
    elif md=="ab":
        loc="s->ram[0x%03X]"%v if v<0x800 else "s->vram[0x%03X]"%(v&0xfff) if v<0x3000 else "ROM[0x%04X]"%v; cyc=6 if rmw else 4
    elif md in("abx","aby"):
        r="g."+md[2]; lo,hi=v,v+255; pg="" if wr or rmw or (v&255)==0 else "c+=((0x%02X+%s)>>8);"%(v&255,r); cyc=7 if rmw else 5 if wr else 4
        if hi<0x800: loc="s->ram[0x%03X+%s]"%(v,r)
        elif 0x2000<=lo and hi<0x3000: loc="s->vram[0x%03X+%s]"%(v&0xfff,r)
        elif (0x9000<=lo or 0x3000<=lo and hi<0x4000) and hi<0x10000 and not lo<=0xae1f<=hi and not wr and not rmw: loc="ROM[0x%04X+%s]"%(v,r)
        else: return "{ pc=0x%04X; goto interp; }"%a,cyc+1,True
        pre=pg
    elif md=="izx": pre="u8 q=0x%02X+g.x; u32 a=s->ram[q]|s->ram[(u8)(q+1)]<<8;"%v; cyc=6
    elif md=="izy": pre="u32 b=s->ram[0x%02X]|s->ram[0x%02X]<<8, a=(b+g.y)&0xffff;"%(v,(v+1)&255)+("" if wr else " "); cyc=6 if wr else 5
    if md in("izx","izy"):
        page="" if wr or md=="izx" else " c+=((a^b)>>8)!=0;"
        if wr: return "{ %s if(a<0x800) s->ram[a]=%s; else if((a&0xf000)==0x2000&&(b&0xf000)==0x2000) s->vram[a&0xfff]=%s; else %s } c+=%d;"%(pre,reg,reg,bail,cyc) if md=="izy" else "{ pc=0x%04X; goto interp; }"%a,cyc,md!="izy"
        return "{ %s u8 v; if(a<0x800) v=s->ram[a]; else if((a&0xf000)==0x2000) v=s->vram[a&0xfff]; else if(a>=0x9000&&a!=0xae1f&&b>=0x9000&&(a^0xae1f)>=0x100) v=ROM[a]; else %s%s %s } c+=%d;"%(pre,bail,page,USE[op],cyc),cyc+1,False
    if wr: return "{ %s=%s; } c+=%d;"%(loc,reg,cyc),cyc,False
    if rmw: return "{ u8 v=%s; %s %s=v; } c+=%d;"%(loc,MOD[op],loc,cyc),cyc,False
    return "{ %s u8 v=%s; %s } c+=%d;"%(pre,loc,USE[op],cyc),cyc+(1 if pre else 0),False
out=[]; ni=0
hl=sorted(h for h in heads if not interp(h))
for h in hl:
    a=h; body=[]; mx=0
    while True:
        if interp(a) or a not in code: body.append("{ pc=0x%04X; goto interp; }"%a); break
        t,m,e=stmt(a); body.append("/*%04X*/ %s"%(a,t)); mx+=m; ni+=1; a+=dec(a)[2]
        if e: break
        if a in heads: body.append(go(a)); break
    out.append("L%04X: if(c+%d>=s->ev){ pc=0x%04X; goto interp; }\n "%(h,mx,h)+"\n ".join(body))
with open(sys.argv[3],"w") as f:
    out=[x.replace("+g."," + g.") for x in out]
    f.write("disp: switch(pc){\n"+" ".join("case 0x%04X: goto L%04X;"%(h,h) for h in hl)+"\n default: goto interp; }\n"+"\n".join(out)+"\n")
print("instructions",ni,"blocks",len(hl),"code",len(code))
