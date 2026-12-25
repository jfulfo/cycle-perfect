"""SingleStepTests/z80 v1 JSON -> plain lines for lean/SstMain.lean. usage: python3 -I sstconv_lean.py SRC DST [max tests per file]"""
import json,os,sys
src,dst=sys.argv[1:3]; mx=int(sys.argv[3]) if len(sys.argv)>3 else 10**9; os.makedirs(dst,exist_ok=True)
for f in sorted(os.listdir(src)):
    if not f.endswith('.json'): continue
    with open(f'{src}/{f}') as h: T=json.load(h)
    with open(f'{dst}/{f[:-5].replace(" ","_")}.txt','w') as o:
        for t in T[:mx]:
            r=[]
            for k in ('initial','final'):
                s=t[k]; r+=[s[q] for q in ('pc','sp','a','f','b','c','d','e','h','l','ix','iy')]
            for k in ('initial','final'):
                m=t[k]['ram']; r.append(len(m)); r+=[q for p in m for q in p]
            o.write(' '.join(map(str,r))+'\n')
