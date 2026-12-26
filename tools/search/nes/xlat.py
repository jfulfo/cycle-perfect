# xlat.py prof out.inc BUSY(hex) [share] : hot program parts -> C++ blocks for nesfast.hpp (NF_XLAT). Made from the game's own program: working copy only, never publish.
import sys
L=open(sys.argv[1]).read().split('\n'); h=L[0].split(); N=int(h[2]); MAP=int(h[3]); BUSY=int(sys.argv[3],16); share=float(sys.argv[4]) if len(sys.argv)>4 else 0.997
I={}
for l in L[1:]:
    if l: q=list(map(int,l.split())); I[q[0]]=q[1:]
MODE={}
def m(name,imm=None,zp=None,zi=None,ab=None,ax=None,ay=None,ix=None,iy=None,idx='x'):
    for k,o in (('im',imm),('zp',zp),('zi',zi),('ab',ab),('ax',ax),('ay',ay),('ix',ix),('iy',iy)):
        if o is not None: MODE[o]=('R',name,k,idx)
for nm,b in (('ORA',0),('AND',0x20),('EOR',0x40),('ADC',0x60),('LDA',0xA0),('CMP',0xC0),('SBC',0xE0)): m('A_'+nm,b|9,b|5,b|0x15,b|0xD,b|0x1D,b|0x19,b|1,b|0x11)
m('A_LDX',0xA2,0xA6,0xB6,0xAE,None,0xBE,idx='y'); m('A_LDY',0xA0,0xA4,0xB4,0xAC,0xBC)
m('A_CPX',0xE0,0xE4,None,0xEC); m('A_CPY',0xC0,0xC4,None,0xCC); m('A_BIT',None,0x24,None,0x2C)
for r,z,zi,ab,ix in (('a',0x85,0x95,0x8D,'x'),('x',0x86,0x96,0x8E,'y'),('y',0x84,0x94,0x8C,'x')): MODE[z]=('W',r,'zp',ix); MODE[zi]=('W',r,'zi',ix); MODE[ab]=('W',r,'ab',ix)
MODE[0x9D]=('W','a','ax','x'); MODE[0x99]=('W','a','ay','y'); MODE[0x81]=('W','a','ix','x'); MODE[0x91]=('W','a','iy','x')
for nm,z,zi,ab,ax in (('M_ASL',6,0x16,0xE,0x1E),('M_ROL',0x26,0x36,0x2E,0x3E),('M_LSR',0x46,0x56,0x4E,0x5E),('M_ROR',0x66,0x76,0x6E,0x7E),('M_INC',0xE6,0xF6,0xEE,0xFE),('M_DEC',0xC6,0xD6,0xCE,0xDE)):
    for o,k in ((z,'zp'),(zi,'zi'),(ab,'ab'),(ax,'ax')): MODE[o]=('M',nm,k,'x')
SIMPLE={0x0A:'{ u32 v=a; M_ASL a=v; }',0x2A:'{ u32 v=a; M_ROL a=v; }',0x4A:'{ u32 v=a; M_LSR a=v; }',0x6A:'{ u32 v=a; M_ROR a=v; }',0xAA:'nz=x=a;',0xA8:'nz=y=a;',0x8A:'nz=a=x;',0x98:'nz=a=y;',0xBA:'nz=x=s;',
 0xE8:'nz=x=(x+1)&0xFF;',0xC8:'nz=y=(y+1)&0xFF;',0xCA:'nz=x=(x-1)&0xFF;',0x88:'nz=y=(y-1)&0xFF;',0x18:'c=0;',0x38:'c=1;',0xB8:'vf=0;',0xD8:'pr&=~(u32)FD;',0xEA:';'}
BR={0x10:'!(nz&0x8080)',0x30:'nz&0x8080',0x50:'!vf',0x70:'vf',0x90:'!c',0xB0:'c',0xD0:'nz&0xFF',0xF0:'!(nz&0xFF)'}
COST={'R':{'im':(2,2),'zp':(2,3),'zi':(2,4),'ab':(3,4),'ax':(3,4),'ay':(3,4),'ix':(2,6),'iy':(2,5)},'W':{'zp':(2,3),'zi':(2,4),'ab':(3,4),'ax':(3,5),'ay':(3,5),'ix':(2,6),'iy':(2,6)},'M':{'zp':(2,5),'zi':(2,6),'ab':(3,6),'ax':(3,7)}}
def info(o): # (kind, length, max cycles) or None
    sl,cnt,op,lo,hi,idle=I[o]; ab=lo|hi<<8; b13=o&0x1FFF
    if op in SIMPLE: k=('S',1,2)
    elif op==0x48 or op==0x08: k=('PH',1,3)
    elif op==0x68: k=('PL',1,4)
    elif op in BR:
        t=b13+2+(lo-256 if lo>127 else lo)
        if t<0 or t>=0x2000 or idle: return None
        k=('B',2,4 if ((b13+2)^t)&0xFF00 else 3)
    elif op==0x4C: 
        if idle: return None
        k=('J',3,3)
    elif op==0x20: k=('C',3,6)
    elif op==0x60: k=('T',1,6)
    elif op in MODE:
        K,nm,md,ix=MODE[op]; ln,cy=COST[K][md]
        if K=='R' and md in('ax','ay','iy'): cy+=1
        if K!='R' and md=='zp' and lo==BUSY: return None
        if md=='ab' and op in (0x8D,0x8E,0x8C,0xAD,0xAE,0xAC,0x2C):
            st=op in (0x8D,0x8E,0x8C); z=ab&7
            if (0x2000<=ab<0x4000 and (z in (3,5,6,7) if st else z==7)) or (st and 0x4011<=ab<=0x4013) or ab in (0x4016,0x4017): return None if b13+3>=0x2000 else ('IO',3,4)
            if st and ab>=0x8000 and (MAP in (1,2) or (MAP==4 and (ab&0xE000)==0x8000)): return None if b13+3>=0x2000 or (ab&0x7FF)==BUSY else ('BK',3,4)
        if md=='ab':
            if 0x2000<=ab<0x6000 and not (K=='R' and ab<0x4000 and (ab&7)==2 and op in (0xAD,0xAE,0xAC,0x2C)) and not (K=='W' and (ab&0xFFF0)==0x4000): return None
            if K=='M' and ab>=0x2000: return None
            if K!='R' and ((ab&0x7FF)==BUSY or ab>=0x6000): return None
        k=(K,ln,cy)
    else: return None
    if b13+k[1]>=0x2000: return None
    return k
tot=sum(q[1]*1 for q in I.values()); srt=sorted((q[1] for q in I.values()),reverse=True); ac=0; TH=1
for q in srt:
    ac+=q
    if ac>=share*tot: TH=max(1,q); break
hot={o for o in I if I[o][1]>=TH and info(o)}
def target(o): # program offset of a static target of JMP/JSR, or None
    sl,cnt,op,lo,hi,idle=I[o]; t=lo|hi<<8; ts=t>>13
    if ts<4: return None
    if ts==sl: return (o&~0x1FFF)|(t&0x1FFF)
    if MAP==2:
        if ts>=6: return N-0x4000+(t&0x3FFF)
        if sl in(4,5): return (o&~0x3FFF)|(t&0x3FFF)
    if MAP==4 and ts==7: return N-0x2000+(t&0x1FFF)
    return None
def slot_ok(o,ts): return o in I and I[o][0]==ts
def brt(o): lo=I[o][3]; return o+2+(lo-256 if lo>127 else lo)
heads=set(); rt=set()
for o in hot:
    k=info(o)
    if k[0]=='B': heads.add(brt(o))
    if k[0] in ('J','C'):
        t=target(o); 
        heads.add(t)
        tt=I[o][3]|I[o][4]<<8
    if k[0] in ('C','BK'): heads.add(o+3)
    if o in hot:
        # after an instruction that is not translated a new block starts
        pass
starts=set(I); prev={}
for o in I:
    k=info(o); ln=k[1] if k else {0x4C:3,0x6C:3,0x20:3}.get(I[o][2],None)
    op=I[o][2]
    if not k:
        for ln in (1,2,3):
            if o+ln in hot: heads.add(o+ln)
for o in hot: # entered from somewhere unknown (indirect jump, return to other bank)
    if not any((o-ln) in hot and info(o-ln)[1]==ln and info(o-ln)[0] not in ('J','C','T','BK') for ln in(1,2,3)): heads.add(o)
heads={o for o in heads if o in hot}
order=sorted(heads); out=[]; blocks=[]
i=0; done=set(); work=list(order)
MAXC=90
while i<len(work):
    b=work[i]; i+=1
    if b in done: continue
    done.add(b); ins=[]; o=b; c=0; pre=0
    while True:
        if o!=b and o in heads: end=('G',o); break
        if o not in hot or I[o][0]!=I[b][0]: end=('E',o); break
        k=info(o)
        if c+k[2]>MAXC and ins: heads.add(o); work.append(o); end=('G',o); break
        ins.append((o,k)); pre=c; c+=k[2]; o+=k[1]
        if k[0]=='BK': end=('E',o); break
        if k[0] in ('J','C','T'): end=None; break
    blocks.append((b,ins,end,pre))
idx={b[0]:i for i,b in enumerate(blocks)}
W=out.append
W('// made by xlat.py from the program of the user\'s own copy: working file, do not publish')
W('#ifdef XL_TABLES')
W('static const u64 XROM=0x%sull; static const int XN=%d;'%(h[1],len(blocks)))
W('static const u32 xoff[XN]={%s};'%','.join(str(b[0]) for b in blocks)); W('static const u16 xslot[XN]={%s};'%','.join(str(I[b[0]][0]<<13) for b in blocks))
W('static const u8 xpre[XN]={%s};'%','.join(str(b[3]) for b in blocks)); W('static const u8 xcnt[XN]={%s};'%','.join(str(len(b[1])) for b in blocks))
mem=[]; st=[0]
for b in blocks: mem+= [q[0] for q in b[1]]; st.append(len(mem))
W('static const u32 xmem[]={%s}; static const u32 xst[XN+1]={%s};'%(','.join(map(str,mem)),','.join(map(str,st))))
W('#endif\n#ifdef XL_LABELS'); W(','.join('&&B_%d'%i for i in range(len(blocks)))); W('#endif\n#ifdef XL_CODE')
def go(o): return 'XGO(%d)'%idx[o] if o in idx else None
for i,(b,ins,end,pre) in enumerate(blocks):
    sl=I[b][0]<<13; W('B_%d: { // %04X'%(i,sl|(b&0x1FFF))); acc=0; lp=None; n=0
    def pc(o): return sl|(o&0x1FFF)
    for o,k in ins:
        s_,cnt,op,lo,hi,idle=I[o]; ab=lo|hi<<8; F='XSLOW(%d,%d,%d)'%(pc(o),-1 if lp is None else pc(lp),acc)
        W('  #undef XF\n  #define XF '+F)
        if k[0]=='S': W('  '+SIMPLE[op]); acc+=2
        elif k[0]=='PH': W('  if(__builtin_expect(s<2,0)) XF; ram[0x100|s]=%s; s--; SMIN'%('(u8)a' if op==0x48 else 'PUTP()|FB|FU')); acc+=3
        elif k[0]=='PL': W('  if(__builtin_expect(s>=0xFD,0)) XF; s++; nz=a=ram[0x100|s]; SMIN'); acc+=4
        elif k[0]=='B':
            t=brt(o); g=go(t); W('  if(%s){ rem-=%d; n.lastpc=%d; %s }'%(BR[op],acc+k[2],pc(o), g if g else 'XEND(%d)'%pc(t))); acc+=2
        elif k[0]=='J': 
            t=target(o); W('  n.db=%d; rem-=%d; n.lastpc=%d; %s'%(hi,acc+3,pc(o), go(t) if t in idx and I[t][0]==ab>>13 else 'XDYN(%d)'%ab))
        elif k[0]=='C':
            t=target(o); r=pc(o)+2; W('  if(__builtin_expect(s<3,0)) XF; ram[0x100|s]=%d; ram[0x100|(s-1)]=%d; s-=2; SMIN n.db=%d; rem-=%d; n.lastpc=%d; %s'%(r>>8,r&255,hi,acc+6,pc(o), go(t) if t in idx and I[t][0]==ab>>13 else 'XDYN(%d)'%ab))
        elif k[0] in ('IO','BK'):
            nm=MODE[op][1]
            W('  { u32 v=XIOR(%d,%d); %s }'%(ab,acc,nm) if MODE[op][0]=='R' else '  %s(%d,%d,%s)'%('XBANK' if k[0]=='BK' else 'XIOW',ab,acc,nm)); acc+=4
        elif k[0]=='T': W('  if(__builtin_expect(s>=0xFD,0)) XF; { u32 t=ram[0x100|(s+1)]|ram[0x100|(s+2)]<<8; if(__builtin_expect((t>=0x1FFF&&t<0x8000)||t==0xFFFF,0)) XF; s+=2; SMIN rem-=%d; n.lastpc=%d; XDYN(t+1) }'%(acc+6,pc(o)))
        else:
            K,nm,md,ix=MODE[op]; cy=COST[K][md][1]
            ea={'zi':'u32 e=(%d+%s)&0xFF;'%(lo,ix),'ax':'u32 l_=%d+x, e=(%d+x)&0xFFFF, cr=l_>>8;'%(lo,ab),'ay':'u32 l_=%d+y, e=(%d+y)&0xFFFF, cr=l_>>8;'%(lo,ab),'ix':'u32 z_=(%d+x)&0xFF, e=ram[z_]|ram[(z_+1)&0xFF]<<8;'%lo,'iy':'u32 l_=ram[%d]+y, e=(l_+(ram[%d]<<8))&0xFFFF, cr=l_>>8;'%(lo,(lo+1)&255)}.get(md,'')
            cr=md in('ax','ay','iy')
            if K=='R':
                if md=='im': W('  { u32 v=%d; %s }'%(lo,nm))
                elif md=='zp': W('  { u32 v=ram[%d]; %s }'%(lo,nm))
                elif md=='zi': W('  { %s u32 v=ram[e]; %s }'%(ea,nm))
                elif md=='ab' and ab<0x2000: W('  { u32 v=ram[%d]; %s }'%(ab&0x7FF,nm))
                elif md=='ab' and ab<0x4000: W('  { if(__builtin_expect(!f2002,0)) XF; u32 v=(n.hit<<6)|(n.ppudb&31); n.w=0; n.ppudb=v; %s }'%nm)
                elif md=='ab': W('  { u32 v; XRD(v,%d) %s }'%(ab,nm))
                else: W('  { %s u32 v; XRD(v,e) %s%s }'%(ea,'rem-=cr; ' if cr else '',nm))
            elif K=='W':
                if md=='zp': W('  ram[%d]=(u8)%s;'%(lo,nm))
                elif md=='ab' and ab<0x2000: W('  ram[%d]=(u8)%s;'%(ab&0x7FF,nm))
                elif md=='ab': W('  /* sound register: no effect */')
                else: W('  { %s %sXST(e,%s) }'%(ea,'if(__builtin_expect(cr&&(e>>8)==0x40,0)) XF; ' if cr else '',nm))
            else:
                if md=='zp': W('  { u32 v=ram[%d]; %s ram[%d]=(u8)v; }'%(lo,nm,lo))
                elif md=='ab': W('  { u32 v=ram[%d]; %s ram[%d]=(u8)v; }'%(ab&0x7FF,nm,ab&0x7FF))
                elif md=='zi': W('  { %s if(__builtin_expect((int)e==kB,0)) XF; u32 v=ram[e]; %s ram[e]=(u8)v; }'%(ea,nm))
                else: W('  { %s if(__builtin_expect(e>=0x2000||(int)(e&0x7FF)==kB,0)) XF; e&=0x7FF; u32 v=ram[e]; %s ram[e]=(u8)v; }'%(ea,nm))
            acc+=cy
        lp=o
    if end: W('  rem-=%d; n.lastpc=%d; %s'%(acc,pc(lp),go(end[1]) if end[0]=='G' else 'XEND(%d)'%pc(end[1])))
    W('}')
W('#undef XF\n#endif')
open(sys.argv[2],'w').write('\n'.join(out)+'\n')
print('blocks',len(blocks),'instructions',len(mem),'of',len(I),'threshold',TH,'hot share %.4f'%(sum(I[o][1] for o in set(mem))/tot))
