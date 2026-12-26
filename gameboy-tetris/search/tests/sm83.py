#!/usr/bin/env python3
"""SingleStepTests/sm83: registers, memory and the per-M-cycle bus activity.  usage: sm83.py FOLDER-WITH-THE-JSON-FILES"""
import ctypes, json, glob, os, sys
from multiprocessing import Pool
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(here)
lib = ctypes.CDLL(os.path.join(root, 'build/sm83.so'))
lib.sm83_mem.restype = ctypes.POINTER(ctypes.c_uint8)
mem = lib.sm83_mem(); St = ctypes.c_int32*12; Log = ctypes.c_uint8*64
K = ['a','b','c','d','e','f','h','l','ime']

def one(path):
    bad = 0; first = None; notes = set(); tests = json.load(open(path))
    for t in tests:
        i, f = t['initial'], t['final']; touched = set()
        for a, v in i['ram']: mem[a] = v; touched.add(a)
        for a, _ in f['ram']: touched.add(a)
        st = St(*[i[k] for k in K], 0, i['sp'], i['pc']); log = Log()
        n = lib.sm83_run(st, log, 16); err = []
        for j, k in enumerate(K):
            if st[j] != f[k]: err.append((k, st[j], f[k]))
        if f.get('ei', 0) != st[9]: err.append(('ei', st[9], f.get('ei', 0)))
        if st[10] != f['sp']: err.append(('sp', st[10], f['sp']))
        if st[11] != f['pc']: err.append(('pc', st[11], f['pc']))
        for a, v in f['ram']:
            if mem[a] != v: err.append((hex(a), mem[a], v))
        cyc = t['cycles']
        if n != len(cyc): err.append(('cycles', n, len(cyc)))
        else:
            for j, c in enumerate(cyc):
                kind = log[4*j+3]; pins = c[2] if c else '---'
                want = 1 if 'r' in pins else 2 if 'w' in pins else 0
                if kind != want: err.append(('bus kind', j, kind, pins)); break
                if kind and ((log[4*j] | log[4*j+1] << 8) != c[0] or log[4*j+2] != c[1]):
                    err.append(('bus', j, c)); break
        for a in touched: mem[a] = 0
        if err:
            bad += 1; first = first or (t['name'], err)
    return os.path.basename(path), len(tests), bad, first

if __name__ == '__main__':
    files = sorted(glob.glob(os.path.join(sys.argv[1], '*.json')))
    tot = badt = badf = 0
    with Pool(3) as p:
        for name, n, bad, first in p.imap(one, files):
            tot += n; badt += bad
            if bad:
                badf += 1; print(f'FAIL {name}: {bad}/{n}  e.g. {first}')
    print(f'sm83: {len(files)} files, {tot} cases, {badt} failing cases in {badf} files')
    sys.exit(badt != 0)
