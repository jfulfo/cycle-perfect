# Finds the delays for mkboot.py. usage: fitboot.py ROM BOOT(SameBoy's own DMG boot ROM) OUT
import subprocess,os,sys
here=os.path.dirname(os.path.abspath(__file__))
rom,boot,timed=sys.argv[1:4]
def run(p):
    subprocess.check_call(['python3',here+'/mkboot.py',boot,timed]+[str(x) for x in p])
    return list(map(int,subprocess.check_output([here+'/../build/sb/bootlen',rom,timed]).split()))
ON=66617+16384; T=5860081+16384
p=[1,0,1,1000,1,0]; o,t=run(p)
need=ON-o; p[0]+=need//7; p[1]=need%7
o,t=run(p); assert o==ON,(o,ON)
per=lambda N:3+7*N-1+4
target=T-t+per(1000); K=13
N=(target//K-6)//7; r=target-K*per(N)
p[2]=K;p[3]=N;p[4]+=r//4;p[5]=r%4
o,t=run(p); e=T-t+p[5]; p[4]+=e//4; p[5]=e%4; o,t=run(p); print(p,o,t); assert (o,t)==(ON,T)
