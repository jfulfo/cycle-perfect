import subprocess,sys,os
f=sys.argv[1]+'/014.mov'; n=sys.argv[2]
if os.path.exists(f):
    r=[list(map(int,l.split())) for l in subprocess.run(['./bin/enstat','-14',f],capture_output=True,text=True).stdout.splitlines()]; e=[x for x in r if x[0]==14]
    if len(e)>=4 and e[2][2]<=138 and e[2][3]==3 and e[3][3]==4:
        i=sum(x[4] for x in r if x[0]<14 or x[1]<=3); open(f'.tmp/nd/pp/b/starts/L14_{n}.mov','wb').write(open(f,'rb').read()[:2*(i+2)]); print(n,'third energizer dot',e[2][2],'frame',sum(x[4] for x in e[:3]),'after the hit',e[2][4],'entry',i,flush=True)
