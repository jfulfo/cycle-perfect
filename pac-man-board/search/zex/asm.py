# small Z80 assembler for the exerciser's source: asm.py SRC OUT (loads at 100h)
import re,sys
src=[l.rstrip('\r\n') for l in open(sys.argv[1],errors='replace')]
def strip(l):
    q=False;o=''
    for ch in l:
        if ch=="'": q=not q
        if ch==';' and not q: break
        o+=ch
    return o.rstrip()
def split(s):
    out=[];cur='';q=False;d=0
    for ch in s:
        if ch=="'": q=not q
        if not q and ch=='<': d+=1; 
        if not q and ch=='>': d-=1
        if ch==',' and not q and d==0: out.append(cur.strip());cur='';continue
        cur+=ch
    out.append(cur.strip()); return [x for x in out if x!='']
sym={}
def ev(e,pc,final):
    e=re.sub(r'(?i)^low\s+(.*)',r'((\1)%256)',e.strip()); e=re.sub(r'(?i)^high\s+(.*)',r'((\1)//256)',e)
    if re.fullmatch(r"'(.)'",e): return ord(e[1])
    t=re.sub(r"'(.)'",lambda m:str(ord(m.group(1))),e); t=re.sub(r"\b([0-9][0-9a-fA-F]*)h\b",lambda m:str(int(m.group(1),16)),t); t=re.sub(r"\$",str(pc),t)
    def r(m):
        k=m.group(0).lower()
        if k in sym: return str(sym[k])
        if final: raise Exception('unknown '+k)
        return '0'
    t=re.sub(r"\b[a-zA-Z_]\w*",r,t); t=re.sub(r"\b0+(\d)",r"\1",t)
    try: return eval(t)
    except Exception: raise Exception("bad expression "+repr(e)+" -> "+repr(t))
R8={'b':0,'c':1,'d':2,'e':3,'h':4,'l':5,'(hl)':6,'a':7}; RP={'bc':0,'de':1,'hl':2,'sp':3}; PQ={'bc':0,'de':1,'hl':2,'af':3}; CC={'nz':0,'z':1,'nc':2,'c':3}; AL={'add':0,'adc':1,'sub':2,'sbc':3,'and':4,'xor':5,'or':6,'cp':7}
def ins(op,a,pc,fin):
    n=lambda e:(lambda v:[v&255,v>>8&255])(ev(e,pc,fin)); b=lambda e:[ev(e,pc,fin)&255]; a=[x if x.startswith("'") else x for x in a]; l=[x.lower() for x in a]
    if op in('di','ei','rrca','rlca'): return [{'di':0xf3,'ei':0xfb,'rrca':0x0f,'rlca':7}[op]]
    if op=='ldir': return [0xed,0xb0]
    if op=='ex' and l==['de','hl']: return [0xeb]
    if op in('push','pop'):
        c=0xc5 if op=='push' else 0xc1
        return [0xdd,c|0x20] if l[0]=='ix' else [0xfd,c|0x20] if l[0]=='iy' else [c|PQ[l[0]]<<4]
    if op=='ret': return [0xc9] if not l else [0xc0|CC[l[0]]<<3]
    if op in('jp','call'): return ([0xc3 if op=='jp' else 0xcd]+n(a[0])) if len(a)==1 else [(0xc2 if op=='jp' else 0xc4)|CC[l[0]]<<3]+n(a[1])
    if op in('inc','dec'): return [(3 if op=='inc' else 11)|RP[l[0]]<<4] if l[0] in RP else [(4 if op=='inc' else 5)|R8[l[0]]<<3]
    if op=='add' and l[0]=='hl': return [9|RP[l[1]]<<4]
    if op in AL:
        x=a[-1]; return [0x80|AL[op]<<3|R8[x.lower()]] if x.lower() in R8 else [0xc6|AL[op]<<3]+b(x)
    if op=='ld':
        d,s=l; S=a[1]; D=a[0]
        if d=='sp' and s=='hl': return [0xf9]
        if d=='(de)' and s=='a': return [0x12]
        if d=='a' and s=='(de)': return [0x1a]
        if d in R8 and s in R8: return [0x40|R8[d]<<3|R8[s]]
        if s[0]=='(' and s!='(hl)':
            if d=='a': return [0x3a]+n(S[1:-1])
            if d=='hl': return [0x2a]+n(S[1:-1])
            return [0xed,0x4b|RP[d]<<4]+n(S[1:-1])
        if d[0]=='(' and d!='(hl)':
            if s=='a': return [0x32]+n(D[1:-1])
            if s=='hl': return [0x22]+n(D[1:-1])
            return [0xed,0x43|RP[s]<<4]+n(D[1:-1])
        if d in R8: return [6|R8[d]<<3]+b(S)
        if d in RP: return [1|RP[d]<<4]+n(S)
    raise Exception('cannot assemble %s %s'%(op,a))
W=lambda v:[v&255,v>>8&255]
def run(fin):
    out={};pc=0x100;skip=0;mac=False;nloc=0
    def data(items):
        nonlocal pc
        for x in items:
            if re.fullmatch(r"'.{2,}'",x) : v=[ord(c) for c in x[1:-1]]
            else: v=[ev(x,pc,fin)&255]
            for q in v: out[pc]=q; pc+=1
    for raw in src:
        l=strip(raw)
        if not l.strip(): continue
        m=re.match(r"^\s*(\w+):?\s*macro",l,re.I)
        if m: mac=True
        if mac:
            if re.search(r'\bendm\b',l): mac=False
            continue
        t=l.strip().split(None,1)[0].lower()
        if t=='if': skip=1; continue
        if t=='else': skip^=1; continue
        if t=='endif': skip=0; continue
        if skip or t in('aseg','end','.title','org'): continue
        lab=None; m=re.match(r"^(\w+):\s*(.*)$",l.strip()) 
        if m: lab,l2=m.group(1),m.group(2)
        elif l[0] not in ' \t': 
            p=l.split(None,1); lab=p[0]; l2=p[1] if len(p)>1 else ''
        else: l2=l.strip()
        p=l2.split(None,1); op=p[0].lower() if p else ''; arg=p[1] if len(p)>1 else ''
        if op=='equ': sym[lab.lower()]=ev(arg,pc,fin); continue
        if lab: sym[lab.lower()]=pc
        if not op: continue
        A=split(arg)
        if op=='db': data(A)
        elif op=='dw':
            for x in A: 
                for q in W(ev(x,pc,fin)): out[pc]=q; pc+=1
        elif op=='ds':
            for i in range(ev(A[0],pc,fin)): out[pc]=0; pc+=1
        elif op=='tstr':
            i0=pc; data(split(A[0].strip('<>'))); 
            while pc<i0+4: out[pc]=0; pc+=1
            for x in A[1:7]: 
                for q in W(ev(x,pc,fin)): out[pc]=q; pc+=1
            data(A[7:9]); 
            for q in W(ev(A[9],pc,fin)): out[pc]=q; pc+=1
            assert pc-i0==20
        elif op=='tmsg':
            i0=pc; data(["'"+A[0].strip("'")+"'"]) 
            while pc<i0+30: out[pc]=ord('.'); pc+=1
            out[pc]=ord('$'); pc+=1
        else:
            for q in ins(op,A,pc,fin): out[pc]=q; pc+=1
    return out,pc
run(False); a,_=run(False); o,e=run(True); assert a.keys()==o.keys(); open(sys.argv[2],'wb').write(bytes(o.get(i,0) for i in range(0x100,e))); print('bytes',e-0x100)
