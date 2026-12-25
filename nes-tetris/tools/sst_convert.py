import json,sys
for f in sys.argv[1:]:
    op=int(f.rsplit('/',1)[1][:2],16); out=[]
    for t in json.load(open(f)):
        o=[op]
        for k in('initial','final'):
            s=t[k]; o+=[s['pc'],s['s'],s['a'],s['x'],s['y'],s['p'],len(s['ram'])]
            for a,v in s['ram']: o+=[a,v]
        c=t['cycles']; o.append(len(c))
        for a,v,w in c: o+=[a,v,1 if w=='write' else 0]
        out.append(' '.join(map(str,o)))
    print('\n'.join(out))
