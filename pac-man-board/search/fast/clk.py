# clk.py LEVEL EVFILE C0 [STEPS]: walks the coin time from C0 (a coin time with the 1 s step) to the 10 s, 1 min, 10 min, 1 h steps of the game's clock; prints T of the first event there
import subprocess,sys,os
from concurrent.futures import ThreadPoolExecutor as X
L,ev,c=sys.argv[1],sys.argv[2],int(sys.argv[3]); P=os.environ['PERFECT']
def T(c):
    e=dict(os.environ,TL='1',DIP=os.environ.get('DIP','CD'),PMWAIT='0'); o=subprocess.run(['nice','-n','15','./fast/evat3',L,'1',P,str(c),ev],env=e,capture_output=True,text=True).stdout
    for l in o.split('\n'):
        if l.startswith('  C'): return int(l.split()[1][1:]),int(l.split()[2][1:])
    return 0,0
with X(8) as x:
    for st,n,name in ((60,10,'10 s'),(600,6,'1 min'),(3600,10,'10 min'),(36000,6,'1 h')):
        cs=[c+st*k for k in range(n)]; r=list(x.map(T,cs)); ts=[a for a,b in r]; i=max(range(n),key=lambda i:ts[i] if ts[i]<51500 else 0); print(name,ts,'coin',cs[i],r[i],flush=True); c=cs[i]
