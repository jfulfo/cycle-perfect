# splice14: starts of level 14 for the second hit: the frames of the real first hit (from multigame2's game) put into the cut movies; checks score, hit and dots with the emulator
import glob,subprocess,re,os
G=open('.tmp/nd/pp/g14_o2_201.mov','rb').read(); O='movies/nocoin_hit/starts_level14'; os.makedirs(O,exist_ok=True); e=84978; seen=set()
for m in sorted(glob.glob('.tmp/nd/pp/b/starts/L14_*.mov')):
    if '_real' in m: continue
    b=bytearray(open(m,'rb').read()); b[:2*(e+4)]=G[:2*(e+4)]
    if bytes(b) in seen: continue
    seen.add(bytes(b)); o=O+'/'+m.split('/')[-1]; open(o,'wb').write(b)
    r=[list(map(int,l.split())) for l in subprocess.run(['./bin/enstat','-14',o],capture_output=True,text=True).stdout.splitlines()]; r=[x for x in r if x[0]==14]
    n=len(b)//2; f=subprocess.run(['./bin/fact',o,str(n-2)],capture_output=True,text=True).stdout; s=[l for l in f.splitlines() if 'score bytes' in l][-1]
    s=int(re.search(r'score bytes (..) (..) (..)',s)[0][-8:].replace(' ','')); d=r[-1][2]; want=249880+1200+5000+10*(d-70)+40-0
    ok=len(r)==3 and abs(s-want)<=60
    print(o.split('/')[-1],'entries',n,'dots',d,'score',s,'expected about',want,'OK' if ok else 'BAD')
    if not ok: os.remove(o)
