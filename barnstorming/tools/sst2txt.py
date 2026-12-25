import json,sys,os
d=sys.argv[1]; docs=[]
import re
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'dis.py')).read()
docs=sorted({int(x,16) for x in re.findall(r'\b(?:i|acc|imm|zp|zpx|zpy|izx|izy|rel|abs|abx|aby|ind):([0-9A-F]{2})\b',src)})
assert len(docs)==151,len(docs)
w=sys.stdout.write
for o in docs:
    for t in json.load(open(f"{d}/{o:02x}.json")):
        L=[o]
        for k in('initial','final'):
            s=t[k];L+=[s['pc'],s['s'],s['a'],s['x'],s['y'],s['p'],len(s['ram'])]
            for r in s['ram']:L+=r[:2]
        L.append(len(t['cycles']))
        for a,v,r in t['cycles']:L+=[a,v,int(r=='write')]
        w(' '.join(map(str,L))+'\n')
