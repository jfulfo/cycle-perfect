#!/usr/bin/env python3
"""A small assembler for the subset of WLA-DX syntax that the mooneye test
suite and gbmicrotest use.  Needed because WLA-DX itself is not installed here.

usage: miniwla.py [-DNAME] COMMON_DIR SOURCE.s OUT.gb      (32 KB+ ROM image)

It only produces test ROMs; nothing in the theorem depends on it.  The
.nintendologo area is left as zeros (no test needs it without a boot ROM).
"""
import re, sys, os

TOK = re.compile(r'''\s*(?:(\$[0-9a-fA-F]+)|(%[01]+)|(\d+)|('(?:.)')|("(?:[^"\\]|\\.)*")|([A-Za-z_@][A-Za-z0-9_.@]*)|(<<|>>|==|!=|&&|\|\||[-+*/&|^~()<>,!#]))''')

class Err(Exception): pass

def tokenize(s):
    out, i = [], 0
    s = s.rstrip()
    while i < len(s):
        if s[i].isspace(): i += 1; continue
        m = TOK.match(s, i)
        if not m: raise Err(f'bad token at {s[i:]!r}')
        k = m.lastindex; t = m.group(k)
        out.append((['hex','bin','dec','chr','str','id','op'][k-1], t))
        i = m.end()
    return out

PREC = {'||':1,'&&':2,'==':3,'!=':3,'|':4,'^':5,'&':6,'<<':7,'>>':7,'+':8,'-':8,'*':9,'/':9,'#':9}

def parse(toks):
    """expression -> AST"""
    pos = 0
    def peek(): return toks[pos] if pos < len(toks) else (None,None)
    def prim():
        nonlocal pos
        k,t = peek(); pos += 1
        if k == 'hex': return ('n', int(t[1:],16))
        if k == 'bin': return ('n', int(t[1:],2))
        if k == 'dec': return ('n', int(t))
        if k == 'chr': return ('n', ord(t[1]))
        if k == 'id': return ('id', t)
        if t == '(':
            e = expr(1)
            if peek()[1] != ')': raise Err('expected )')
            pos += 1; return e
        if t in ('-','+','<','>','~'): return ('u', t, prim())
        raise Err(f'unexpected {t!r} in expression')
    def expr(p):
        nonlocal pos
        l = prim()
        while peek()[0] == 'op' and PREC.get(peek()[1],0) >= p:
            o = peek()[1]; pos += 1
            r = expr(PREC[o]+1)
            l = ('b', o, l, r)
        return l
    e = expr(1)
    if pos != len(toks): raise Err(f'trailing tokens {toks[pos:]}')
    return e

class Sec:
    def __init__(s, bank, kind, name):
        s.bank, s.kind, s.name = bank, kind, name    # kind: abs, force, free
        s.items, s.pos, s.base = [], 0, None

class Asm:
    def __init__(a, common):
        a.common = common; a.defs = {}; a.macros = {}; a.labels = {}   # name -> (sec, off) or int
        a.order = []; a.secs = []; a.bank = 1; a.org = {}; a.calls = 0
        a.parent = ''; a.minus = {}; a.plus = []; a.seq = 0
        a.cur = None; a.saved = None; a.hdr = {}; a.banks = 2; a.struct = {}
        a.ram = []       # (slot, addr or None, [(name,size,advance)])
        a.src = '?'
    # --- symbols ---
    def scoped(a, name, sec=None, parent=None):
        sec = sec or a.cur; parent = a.parent if parent is None else parent
        if name.startswith('@'): return f'{parent}/{name}'
        if name.startswith('_') and not name.startswith('_sizeof'): return f'#{id(sec)}/{name}'
        return name
    def ev(a, e, env=None):
        k = e[0]
        if k == 'n': return e[1]
        if k == 'id': return a.lookup(e[1], env)
        if k == 'u':
            v = a.ev(e[2], env)
            return {'-':-v,'+':v,'<':v&255,'>':(v>>8)&255,'~':~v}[e[1]]
        x, y = a.ev(e[2], env), a.ev(e[3], env)
        return {'+':lambda:x+y,'-':lambda:x-y,'*':lambda:x*y,'/':lambda:x//y,'#':lambda:x%y,'&':lambda:x&y,'|':lambda:x|y,
                '^':lambda:x^y,'<<':lambda:x<<y,'>>':lambda:x>>y,'==':lambda:int(x==y),'!=':lambda:int(x!=y),
                '&&':lambda:int(bool(x and y)),'||':lambda:int(bool(x or y))}[e[1]]()
    def lookup(a, n, env):
        if n in a.defs: return a.defs[n]
        if env is not None:
            sec, parent = env
            if n.startswith('_sizeof_'): return a.sizeof(n[8:])
            q = a.scoped(n, sec, parent)
            for c in (q, n):
                if c in a.labels:
                    l = a.labels[c]
                    return l if isinstance(l, int) else l[0].addr() + l[1]
        raise KeyError(n)
    def sizeof(a, n):
        if ('size', n) in a.labels: return a.labels[('size', n)]
        sec, off = a.labels[n]
        nxt = [o for (nm, s, o) in a.order if s is sec and o > off and nm[0] not in '#/' and '/' not in nm]
        return min(nxt + [sec.pos]) - off
    # --- output ---
    def put(a, item, size):
        a.cur.items.append((a.cur.pos, item, a.parent, a.src)); a.cur.pos += size
    def label(a, n):
        q = a.scoped(n)
        if q in a.labels: raise Err(f'duplicate label {q}')
        a.labels[q] = (a.cur, a.cur.pos); a.order.append((q, a.cur, a.cur.pos))
        if n[0] not in '@_': a.parent = n
    def newabs(a, off):
        s = Sec(a.bank, 'abs', ''); s.base = off; a.secs.append(s); a.cur = s
    # --- lines ---
    def file(a, path):
        for nm in (path, os.path.join(a.common, path)):
            if os.path.exists(nm): path = nm; break
        a.lines(re.sub(r'/\*.*?\*/', lambda m: '\n' * m.group(0).count('\n'),
                       open(path, encoding='utf-8').read(), flags=re.S).split('\n'), None, path)
    @staticmethod
    def strip(l):
        out, q = '', False
        i = 0
        while i < len(l):
            c = l[i]
            if c == '"': q = not q
            if c == "'" and not q and i+2 < len(l) and l[i+2] == "'": out += l[i:i+3]; i += 3; continue
            if (c == ';' or l[i:i+2] == '//') and not q: break
            out += c; i += 1
        return out.rstrip()
    def sub(a, l, fr):
        """macro argument substitution in one line"""
        if fr is None: return l
        l = l.replace('\\@', str(fr['id']))
        l = re.sub(r'\\(\d+)', lambda m: fr['args'][int(m.group(1))-1] if int(m.group(1)) <= len(fr['args']) else '', l)
        named = dict(fr['named']); named['NARGS'] = str(len(fr['args']))
        def r(m):
            w = m.group(0)
            if w[0] == '"': return w
            return named.get(w, w)
        return re.sub(r'"[^"]*"|(?<![\w.@$%])[A-Za-z_@][\w.@]*', r, l)
    BLOCK = {'.repeat':'.endr','.macro':'.endm'}
    def lines(a, ls, fr, src):
        i = 0
        while i < len(ls):
            raw = a.strip(ls[i]); a.src = f'{src}:{i+1}'; i += 1
            if not raw.strip(): continue
            word = raw.split()[0].lower()
            try:
                if word in ('.macro', '.repeat'):
                    body, d, end = [], 1, a.BLOCK[word]
                    while True:
                        w = (a.strip(ls[i]).split() or [''])[0].lower()
                        if w == word: d += 1
                        if w == end: d -= 1
                        i += 1
                        if d == 0: break
                        body.append(ls[i-1])
                    if word == '.macro':
                        p = raw.replace(',', ' ').split()
                        a.macros[p[1]] = (p[3:] if len(p) > 2 and p[2].upper() == 'ARGS' else [], body)
                    else:
                        l = a.sub(raw, fr)
                        m = re.match(r'\s*\.repeat\s+(.*?)(?:\s+index\s+(\w+))?\s*$', l, re.I)
                        n = a.const(m.group(1))
                        for k in range(n):
                            f2 = fr or {'id': 0, 'args': [], 'named': {}}
                            if m.group(2):
                                f2['named'] = dict(f2['named']); f2['named'][m.group(2)] = str(k)
                            a.lines(body, f2, src)
                    continue
                if word in ('.if', '.ifdef', '.ifndef', '.ifgreq', '.ifleeq'):
                    l = a.sub(raw, fr); arg = l.split(None, 1)[1]
                    if word == '.if': c = a.const(arg) != 0
                    elif word == '.ifdef': c = arg.strip() in a.defs
                    elif word == '.ifndef': c = arg.strip() not in a.defs
                    else:
                        x, y = arg.split(); x, y = a.const(x), a.const(y)
                        c = x >= y if word == '.ifgreq' else x <= y
                    th, el, d, which = [], [], 1, 0
                    while True:
                        w = (a.strip(ls[i]).split() or [''])[0].lower(); i += 1
                        if w.startswith('.if'): d += 1
                        elif w == '.endif':
                            d -= 1
                            if d == 0: break
                        elif w == '.else' and d == 1: which = 1; continue
                        (el if which else th).append(ls[i-1])
                    a.lines(th if c else el, fr, src)
                    continue
                if word in ('.struct', '.ramsection', '.memorymap', '.gbheader'):
                    body = []
                    end = {'.struct':'.endst','.ramsection':'.ends','.memorymap':'.endme','.gbheader':'.endgb'}[word]
                    while (a.strip(ls[i]).split() or [''])[0].lower() != end:
                        t = a.strip(ls[i]).split()
                        if t: body.append(t)
                        i += 1
                    i += 1
                    if word == '.struct': a.struct[raw.split()[1]] = [(t[0], a.fsize(t[1:])) for t in body]
                    if word == '.ramsection': a.ramsec(raw, body)
                    continue
                a.line(a.sub(raw, fr), fr)
            except (Err, KeyError, IndexError, TypeError, ValueError) as e:
                raise SystemExit(f'{a.src}: {type(e).__name__} {e}: {raw.strip()}')
    def fsize(a, t):
        k = t[0].lower().lstrip('.')
        if k == 'db': return 1
        if k == 'dw': return 2
        if k in ('ds','dsb'): return a.const(' '.join(t[1:]))
        raise Err(f'field {t}')
    def ramsec(a, raw, body):
        m = re.search(r'slot\s+(\w+)', raw); slot = a.const(m.group(1))
        o = re.search(r'orga\s+(\S+)', raw); adr = a.const(o.group(1)) if o else None
        fs = []
        for t in body:
            if t[1].lower() == 'instanceof':
                fs.append((t[0], 0))
                for (n, z) in a.struct[t[2]]: fs.append((f'{t[0]}.{n}', z))
            else: fs.append((t[0], 0 if t[1].startswith('.') else a.fsize(t[1:])))
        a.ram.append((slot, adr, fs))
    def const(a, s): return a.ev(parse(tokenize(s)))
    def splitargs(a, s):
        toks = tokenize(s); args, cur = [], []
        def operand(t): return t[0] != 'op' or t[1] == ')'
        depth = 0
        for t in toks:
            if t[1] == ',' and depth == 0:
                args.append(cur); cur = []; continue
            if cur and depth == 0 and operand(cur[-1]) and (t[0] != 'op' or t[1] == '('):
                args.append(cur); cur = []
            if t[1] == '(' : depth += 1
            if t[1] == ')' : depth -= 1
            cur.append(t)
        if cur: args.append(cur)
        out = []
        for g in args:
            txt = ' '.join(t[1] for t in g)
            if not (len(g) == 1 and g[0][0] == 'str'):
                try: txt = str(a.ev(parse(g)))
                except (Err, KeyError): pass
            out.append(txt)
        return out
    def line(a, l, fr):
        s = l.strip()
        m = re.match(r'(-+|\++)(?=\s|$)', s)
        if m:
            t = m.group(1); a.seq += 1
            if t[0] == '-': a.minus[t] = (a.cur, a.cur.pos)
            else: a.plus.append((t, a.seq, (a.cur, a.cur.pos)))
            s = s[m.end():].strip()
        m = re.match(r'([A-Za-z_@][\w.@]*):(?!=)', s)
        if m:
            a.label(m.group(1)); s = s[m.end():].strip()
        if not s: return
        p = s.split(None, 1); op = p[0]; rest = p[1] if len(p) > 1 else ''
        if op in a.macros:
            names, body = a.macros[op]; a.calls += 1
            args = a.splitargs(rest)
            a.lines(body, {'id': a.calls, 'args': args, 'named': dict(zip(names, args))}, f'{a.src}>{op}')
            return
        if op[0] == '.': return a.directive(op.lower(), rest, fr)
        a.instr(op.lower(), rest)
    def directive(a, d, r, fr):
        if d == '.define':
            n, v = (r.split(None, 1) + ['1'])[:2]
            v = v.strip()
            a.defs[n] = v[1:-1] if v[0] == '"' else a.const(v)
        elif d == '.include': 
            keep = a.src; a.file(r.strip().strip('"')); a.src = keep
        elif d in ('.db', '.dw'):
            sz = 1 if d == '.db' else 2
            for g in a.splitlist(r):
                if len(g) == 1 and g[0][0] == 'str':
                    for ch in g[0][1][1:-1]: a.put(('n', 1, ('n', ord(ch))), 1)
                else: a.put(('n', sz, parse(g)), sz)
        elif d in ('.ds', '.dsb'):
            g = a.splitlist(r); n = a.ev(parse(g[0])); v = a.ev(parse(g[1])) if len(g) > 1 else 0
            for _ in range(n): a.put(('n', 1, ('n', v)), 1)
        elif d == '.org': a.newabs(a.const(r))
        elif d == '.bank':
            m = re.match(r'(.+?)(?:\s+slot\s+.*)?$', r); a.bank = a.const(m.group(1)); a.newabs(0)
        elif d == '.section':
            m = re.match(r'"([^"]*)"\s*(\w*)', r); kind = (m.group(2) or 'free').lower()
            a.saved = a.cur; s = Sec(a.bank, kind, m.group(1))
            if kind == 'force': s.base = a.cur.base + a.cur.pos
            a.secs.append(s); a.cur = s
        elif d == '.ends':
            force = a.cur.kind == 'force'; z = a.cur.pos; a.cur = a.saved
            if force: a.newabs(a.cur.base + a.cur.pos + z)
        elif d == '.incbin':
            m = re.match(r'"([^"]*)"(?:\s+fsize\s+(\w+))?', r)
            b = open(os.path.join(a.common, m.group(1)), 'rb').read()
            if m.group(2): a.defs[m.group(2)] = len(b)
            for v in b: a.put(('n', 1, ('n', v)), 1)
        elif d == '.shift': fr['args'].pop(0)
        elif d == '.rombanks': a.banks = a.const(r)
        elif d in ('.name', '.licenseecodenew'): a.hdr[d] = r.strip().strip('"')
        elif d in ('.cartridgetype', '.ramsize', '.countrycode', '.version'): a.hdr[d] = a.const(r)
        elif d in ('.romdmg', '.romgbc', '.romsgb', '.romsize', '.nintendologo', '.computegbchecksum',
                   '.computegbcomplementcheck', '.rombanksize'): a.hdr[d] = 1
        elif d == '.emptyfill': a.hdr[d] = a.const(r)      # WLA's default is $00
        else: raise Err(f'directive {d}')
    def splitlist(a, r):
        """`.db` list: separated by commas or just spaces"""
        toks = tokenize(r); out, cur, depth = [], [], 0
        for t in toks:
            if t[1] == ',' and depth == 0: out.append(cur); cur = []; continue
            if cur and depth == 0 and (cur[-1][0] != 'op' or cur[-1][1] == ')') and t[0] != 'op': out.append(cur); cur = []
            depth += (t[1] == '(') - (t[1] == ')')
            cur.append(t)
        if cur: out.append(cur)
        return out
    # --- instructions ---
    R8 = {'b':0,'c':1,'d':2,'e':3,'h':4,'l':5,'(hl)':6,'a':7}
    R16 = {'bc':0,'de':1,'hl':2,'sp':3}; R16S = {'bc':0,'de':1,'hl':2,'af':3}
    CC = {'nz':0,'z':1,'nc':2,'c':3}
    ALU = {'add':0,'adc':1,'sub':2,'sbc':3,'and':4,'xor':5,'or':6,'cp':7}
    ROT = {'rlc':0,'rrc':1,'rl':2,'rr':3,'sla':4,'sra':5,'swap':6,'srl':7}
    ONE = {'nop':0,'rlca':7,'rrca':15,'rla':23,'rra':31,'daa':39,'cpl':47,'scf':55,'ccf':63,'halt':0x76,
           'ei':0xfb,'di':0xf3,'reti':0xd9}
    def instr(a, op, r):
        o = []; depth = 0; cur = ''
        for ch in r:
            if ch == ',' and depth == 0: o.append(cur.strip()); cur = ''; continue
            depth += (ch == '(') - (ch == ')'); cur += ch
        if cur.strip(): o.append(cur.strip())
        n = [re.sub(r'\s+', '', x).lower() for x in o]
        def mem(x):
            if not (x.startswith('(') and x.endswith(')')): return None
            d = 0
            for i, ch in enumerate(x):
                d += (ch == '(') - (ch == ')')
                if d == 0 and i < len(x)-1: return None
            return x[1:-1]
        def E(x):
            if re.fullmatch(r'-+', x): 
                l = a.minus[x]; return ('loc', l)
            if re.fullmatch(r'\++', x): return ('fwd', x, a.seq)
            return parse(tokenize(x))
        def b(*v): 
            for x in v: a.put(('n', 1, ('n', x)), 1)
        def b1(opc, x): b(opc); a.put(('n', 1, E(x)), 1)
        def b2(opc, x): b(opc); a.put(('n', 2, E(x)), 2)
        def rel(opc, x): b(opc); a.put(('r', E(x)), 1)
        R8, R16, CC = a.R8, a.R16, a.CC
        if op in a.ONE: return b(a.ONE[op])
        if op == 'stop': return b(0x10, 0)
        if op == 'ld':
            d, s = n; D, S = o
            if d in R8 and s in R8 and not (d == s == '(hl)'): return b(0x40 | R8[d] << 3 | R8[s])
            sp = {'(bc)':0x02,'(de)':0x12,'(hl+)':0x22,'(hli)':0x22,'(hl-)':0x32,'(hld)':0x32}
            if d in sp and s == 'a': return b(sp[d])
            if s in sp and d == 'a': return b(sp[s] | 8)
            if d == 'a' and s in ('($ff00+c)', '(c)'): return b(0xf2)
            if s == 'a' and d in ('($ff00+c)', '(c)'): return b(0xe2)
            if d == 'sp' and s == 'hl': return b(0xf9)
            if d == 'hl' and s.startswith('sp') and len(s) > 2:
                x = S[S.lower().index('sp')+2:].strip()
                return b1(0xf8, x if x[0] == '-' else x.lstrip('+'))
            if d == 'a' and mem(S): return b2(0xfa, mem(S))
            if s == 'a' and mem(D): return b2(0xea, mem(D))
            if s == 'sp' and mem(D): return b2(0x08, mem(D))
            if d in R16: return b2(0x01 | R16[d] << 4, S)
            if d in R8: return b1(0x06 | R8[d] << 3, S)
            raise Err('ld operands')
        if op == 'ldh':
            d, s = n; D, S = o
            if d == 'a':
                return b(0xf2) if s in ('(c)', '($ff00+c)') else b1(0xf0, mem(S))
            return b(0xe2) if d in ('(c)', '($ff00+c)') else b1(0xe0, mem(D))
        if op == 'add' and n[0] == 'hl': return b(0x09 | R16[n[1]] << 4)
        if op == 'add' and n[0] == 'sp': return b1(0xe8, o[1].lstrip('+'))
        if op in a.ALU:
            x, X = (n[1], o[1]) if len(n) == 2 else (n[0], o[0])
            return b(0x80 | a.ALU[op] << 3 | R8[x]) if x in R8 else b1(0xc6 | a.ALU[op] << 3, X)
        if op in ('inc', 'dec'):
            k = op == 'dec'
            return b((0x0b if k else 0x03) | R16[n[0]] << 4) if n[0] in R16 else b((5 if k else 4) | R8[n[0]] << 3)
        if op in a.ROT: return b(0xcb, a.ROT[op] << 3 | R8[n[0]])
        if op in ('bit', 'res', 'set'):
            b(0xcb); base = {'bit':0x40,'res':0x80,'set':0xc0}[op] | R8[n[1]]
            return a.put(('n', 1, ('b', '|', ('n', base), ('b', '<<', E(o[0]), ('n', 3)))), 1)
        if op == 'push': return b(0xc5 | a.R16S[n[0]] << 4)
        if op == 'pop': return b(0xc1 | a.R16S[n[0]] << 4)
        if op == 'ret': return b(0xc0 | CC[n[0]] << 3) if n else b(0xc9)
        if op == 'rst': return a.put(('n', 1, ('b', '|', ('n', 0xc7), E(o[0]))), 1)
        if op == 'jp' and n[0] in ('hl', '(hl)'): return b(0xe9)
        if op in ('jp', 'call', 'jr'):
            if len(n) == 2: c = CC[n[0]] << 3; t = o[1]
            else: c = None; t = o[0]
            if op == 'jr': return rel(0x18 if c is None else 0x20 | c, t)
            if op == 'jp': return b2(0xc3 if c is None else 0xc2 | c, t)
            return b2(0xcd if c is None else 0xc4 | c, t)
        raise Err(f'instruction {op}')
    # --- link ---
    def link(a):
        Sec.addr = lambda s: s.base if s.bank == 0 else 0x4000 + s.base
        used = {k: [] for k in range(a.banks)}
        for s in a.secs:
            if s.kind != 'free' and s.pos: used[s.bank].append((s.base, s.base + s.pos))
        used[0].append((0, 0x150))
        for s in a.secs:
            if s.kind == 'free' and s.pos:
                at = 0
                for lo, hi in sorted(used[s.bank]):
                    if at + s.pos <= lo: break
                    at = max(at, hi)
                if at + s.pos > 0x4000: raise SystemExit(f'section {s.name} does not fit')
                s.base = at; used[s.bank].append((at, at + s.pos))
            elif s.kind == 'free': s.base = 0
        start = {2: 0xc000, 3: 0xa000, 4: 0xff80}
        fixed = [r for r in a.ram if r[1] is not None]; free = [r for r in a.ram if r[1] is None]
        ru = {k: [] for k in start}
        def place(slot, at, fs):
            t = at
            for (n, z) in fs:
                a.labels[n] = t; a.labels[('size', n)] = z; t += z
            ru[slot].append((at, t))
        for slot, adr, fs in fixed: place(slot, adr, fs)
        for slot, adr, fs in free:
            z = sum(x[1] for x in fs); at = start[slot]
            for lo, hi in sorted(ru[slot]):
                if at + z <= lo: break
                at = max(at, hi)
            place(slot, at, fs)
        rom = bytearray([a.hdr.get('.emptyfill', 0) & 255]) * (0x4000 * a.banks)
        for s in a.secs:
            for (off, it, parent, src) in s.items:
                try:
                    at = s.bank * 0x4000 + s.base + off; e = it[1] if it[0] == 'r' else it[2]
                    if e[0] == 'loc': v = e[1][0].addr() + e[1][1]
                    elif e[0] == 'fwd':
                        v = next(l[0].addr() + l[1] for (t, q, l) in a.plus if t == e[1] and q > e[2])
                    else: v = a.ev(e, (s, parent))
                    if it[0] == 'r':
                        dlt = v - (s.addr() + off + 1)
                        if not -128 <= dlt <= 127: raise Err('relative jump out of range')
                        rom[at] = dlt & 255
                    else:
                        for k in range(it[1]): rom[at + k] = (v >> (8 * k)) & 255
                except (Err, KeyError, StopIteration) as ex:
                    raise SystemExit(f'{src}: {type(ex).__name__} {ex}')
        h = a.hdr
        rom[0x104:0x134] = bytes(48)
        rom[0x134:0x144] = h.get('.name', '').encode().ljust(16, b'\0')[:16]
        rom[0x144:0x146] = h.get('.licenseecodenew', '\0\0').encode()
        rom[0x146] = 3 if '.romsgb' in h else 0; rom[0x147] = h.get('.cartridgetype', 0)
        rom[0x148] = {2:0,4:1,8:2,16:3,32:4,64:5,128:6,256:7,512:8}[a.banks]
        rom[0x149] = h.get('.ramsize', 0); rom[0x14a] = h.get('.countrycode', 0); rom[0x14b] = 0x33
        rom[0x14c] = h.get('.version', 0)
        c = 0
        for i in range(0x134, 0x14d): c = (c - rom[i] - 1) & 255
        rom[0x14d] = c
        rom[0x14e] = rom[0x14f] = 0; g = sum(rom) & 0xffff; rom[0x14e], rom[0x14f] = g >> 8, g & 255
        return bytes(rom)

if __name__ == '__main__':
    args = sys.argv[1:]; defs = [x[2:] for x in args if x.startswith('-D')]
    common, src, out = [x for x in args if not x.startswith('-D')]
    a = Asm(common); a.defs.update({d: 1 for d in defs}); a.newabs(0); a.file(src)
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    rom = a.link()      # first: a source that does not link must not leave an empty file
    open(out, 'wb').write(rom)
