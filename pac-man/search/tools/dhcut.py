# dhcut: movies of level 13 with a hit at dot 78 (two more ghosts eaten): cut one frame after the third energizer if it lies at dots 85-125
import glob,subprocess,os
D='.tmp/nd/dh/'; os.makedirs(D+'starts',exist_ok=True)
for f in sorted(glob.glob(D+'o*/013.mov')):
    n=f.split('/')[-2][1:]; o=D+f'starts/L13_{n}.mov'
    if os.path.exists(D+n+'.txt'): continue
    r=[list(map(int,l.split())) for l in subprocess.run(['./bin/enstat','-13',f],capture_output=True,text=True).stdout.splitlines()]; e=[x for x in r if x[0]==13]; open(D+n+'.txt','w').write(str(e))
    if len(e)<4 or not 85<=e[2][2]<=125: continue
    i=sum(x[4] for x in r if x[0]<13 or x[1]<=3); b=open(f,'rb').read()[:2*(i+2)]; open(o,'wb').write(b); print(o,'third energizer dot',e[2][2],'frame',sum(x[4] for x in e[:3]),'entry',i)
