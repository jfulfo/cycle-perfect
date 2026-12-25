"""Convert SingleStepTests/65x02 6502/v1 JSON files to plain lines for SstMain.lean.
usage: python3 -I tools/sst_convert.py sst/json sst/txt"""
import json, os, sys
src, dst = sys.argv[1:3]; os.makedirs(dst, exist_ok=True)
for f in sorted(os.listdir(src)):
    if not f.endswith('.json'): continue
    with open(f'{src}/{f}') as h: tests = json.load(h)
    with open(f'{dst}/{f[:-5]}.txt', 'w') as o:
        for t in tests:
            r = []
            for k in ('initial', 'final'):
                s = t[k]; r += [s['pc'], s['s'], s['a'], s['x'], s['y'], s['p']]
            for k in ('initial', 'final'):
                m = t[k]['ram']; r.append(len(m)); r += [q for p in m for q in p]
            o.write(' '.join(map(str, r)) + '\n')
