# mini 6502 assembler: list of lines; labels "x:"; returns bytes
import re
from dis6502 import OPS,LEN,mem
T={}
for i,(o,m) in enumerate(OPS):
    if (o,m) not in T: T[(o,m)]=i
T[('NOP','imp')]=0xEA; T[('SBC','imm')]=0xE9
def asm(src,org,syms=None):
    syms=dict(syms or {}); out=b''
    for p in (0,0,0,1):
        pc=org; b=bytearray()
        def val(e):
            e=e.strip(); lo=hi=False
            if e[0]=='<': lo=True;e=e[1:]
            elif e[0]=='>': hi=True;e=e[1:]
            r=0; ok=True
            for sg,t in re.findall(r'([+-]?)\s*([$\w.]+)',e):
                if t[0]=='$': v=int(t[1:],16)
                elif t[0].isdigit(): v=int(t)
                elif t in syms: v=syms[t]
                elif p==0: v=0x1000
                else: raise Exception("undef "+t)
                r+= -v if sg=='-' else v
            return (r&255) if lo else ((r>>8)&255) if hi else r
        for ln in src.split('\n'):
            ln=ln.split(';')[0].strip()
            m=re.match(r'(\w+):\s*(.*)',ln)
            if m: syms[m.group(1)]=pc; ln=m.group(2)
            if not ln: continue
            m=re.match(r'(\w+)\s*=\s*(.+)',ln)
            if m: syms[m.group(1)]=val(m.group(2)); continue
            t=ln.split(None,1); op=t[0].upper(); a=t[1].strip() if len(t)>1 else ''
            if op=='.BYTE':
                for e in a.split(','): b.append(val(e)&255)
                pc=org+len(b); continue
            if op=='.WORD':
                for e in a.split(','): v=val(e); b+=bytes([v&255,(v>>8)&255])
                pc=org+len(b); continue
            if a=='' : md='acc' if (op,'acc') in T else 'imp'; v=None
            elif a.upper()=='A': md='acc';v=None
            elif a[0]=='#': md='imm'; v=val(a[1:])&255
            else:
                mm=re.match(r'\((.+),X\)$',a) or None
                if mm: md='izx'; v=val(mm.group(1))
                elif re.match(r'\((.+)\),Y$',a): md='izy'; v=val(a[1:a.index(')')])
                elif a[0]=='(': md='ind'; v=val(a[1:-1])
                else:
                    ix=''
                    if a.endswith(',X'): ix='x';a=a[:-2]
                    elif a.endswith(',Y'): ix='y';a=a[:-2]
                    v=val(a)
                    if (op,'rel') in T: md='rel'; v=v-(pc+2); assert p==0 or -128<=v<=127,(ln,v); v&=255
                    else:
                        z={'':'zp','x':'zpx','y':'zpy'}[ix]; w={'':'abs','x':'abx','y':'aby'}[ix]
                        md=z if v<256 and (op,z) in T else w
            b.append(T[(op,md)]); n=LEN[md]
            if n==2: b.append(v&255)
            if n==3: b+=bytes([v&255,(v>>8)&255])
            pc=org+len(b)
        out=bytes(b)
    return out,syms
