# At most ONE wait (exact push) anywhere. The first fruit must be eaten; env PAUSE (20) seconds without the card after each hold; the common stop file (STOPF) is obeyed: no new piece, and a running one is ended within 2 seconds, its frame range is lost, nothing else.
# evo5.py NAME BEGFILE WAITS "NMAX,NMAX.." HOURS: joystick-only search in two steps, under the card lock, at most 55 s a hold.
# A: a random sample of the human tree (dfs6r THIN) finds events with at most one way missing (6+ half-steps). B: around each of them (the play kept up to BACK frames before the event) every play of the rule, only for the same event frame: many more events with the same ghosts. Children with fewer ways missing or T nearer to the window go on.
# local/log/NAME.log; events with everything: local/log/NAME.full (T, frame, half-steps, Pac-Man steps, file); NAME.stop ends it
import sys,os,re,subprocess,time,random,glob,fcntl,heapq
N,BEG,W,EN,HRS=sys.argv[1],sys.argv[2],sys.argv[3],[int(x) for x in sys.argv[4].split(',')],float(sys.argv[5])
B=os.path.dirname(os.path.abspath(__file__))+'/'; os.chdir(B); S0=os.environ['START']; LOG=open(B+'local/log/%s.log'%N,'a',1); FULL=open(B+'local/log/%s.full'%N,'a',1); LK=os.environ.get('CARDLOCK',B+'local/card.lock')
PAUSE=float(os.environ.get('PAUSE','20')); STOPF=os.environ.get('STOPF',B+'local/STOP'); PROG=os.environ.get('PROG','./dfs6r')
D=B+'local/hits/'+N; os.makedirs(D,exist_ok=True); seen={}; q=[]; cnt=0; t_end=time.time()+HRS*3600; seed=int(time.time())%100000
rx=re.compile(r'event n (\d+) .*?none (-?\d+) up (-?\d+) left (-?\d+) right (-?\d+) down (-?\d+).*missing ways (\d+), ghost steps (\d), Pac-Man (\d), energizer (\d), ghosts eaten (\d), dots (\d+), pushes (\d+), waits (\d)')
fx=re.compile(r'h_L\d+_(-?\d+)_n(\d+)_d(\d+)_e(\d)_g(\d)_s(\d)_m(\d)')
def run(mov,nmax,secs,env,sub):
    d=D+'/'+sub; os.makedirs(d,exist_ok=True); e=dict(os.environ,MISS='2',SAVEM='2',EXTRA='2',STACK='5000000',STRICT='7',CUT='2',FRUIT='1',**{k:str(v) for k,v in env.items()})
    if os.path.exists(STOPF): return '',d
    import tempfile
    with tempfile.TemporaryFile('w+') as f:      # output to a file, so that a full pipe cannot block the program
        r=subprocess.Popen(['nice','-n','10',PROG,mov+':16','0',str(nmax),str(secs),'0',d,'2'],env=e,stdout=f,stderr=subprocess.STDOUT); t1=time.time()
        while r.poll() is None:
            if os.path.exists(STOPF) or time.time()-t1>58: r.terminate(); r.wait(); f.seek(0); return 'ENDED at %.0f s '%(time.time()-t1)+f.read()[-150:],d
            time.sleep(0.5)
        f.seek(0); o=f.read()
    return o,d
def score(m,s,p,T,n):   # smaller is better: ways missing, then distance below the window with what the clock may still add
    return m*3000+(0 if p==2 else 1500)+((max(0,abs(50681-T)-30) if n%6 else min(max(0,abs(50681-T)-30),max(0,abs(50597-T)-25))) if m==0 and p==2 else 0)   # best: the usual T, which moves over 36 cycles with the start time, covers 50,676-50,686
def take(o,d,gen,par):
    global cnt; out=[]
    fs={}
    for f in glob.glob(d+'/*.mov'): 
        a=fx.search(f)
        if a: fs.setdefault((int(a[2]),int(a[3]),int(a[6]),int(a[7])),[]).append((int(a[1]),f))
    c={}
    for l in o.split('\n'):
        a=rx.search(l)
        if not a: continue
        n,t0,tu,tl,tr,td,m,s,p,en,ea,dots,pu,w=map(int,a.groups()); c[m,p]=c.get((m,p),0)+1
        T=max(tl,tr,-1); T=T if T>0 else max(tu+620 if tu>0 else 0,t0+700 if t0>0 else 0); k=(n,dots,s,m); f=[x for x in fs.get(k,[]) if x[0] in(t0,tu,tl,tr,td)] or fs.get(k,[])
        if not f: continue
        key=(n,m,s,p,dots,T)
        if key in seen: continue
        seen[key]=1; fn=min(f,key=lambda x:abs(x[0]-T))[1]
        if m==0 and p==2: FULL.write('%d n%d mod6 %d s%d dots %d en %d eaten %d pushes %d waits %d none %d up %d left %d right %d down %d %s\n'%(T,n,n%6,s,dots,en,ea,pu,w,t0,tu,tl,tr,td,fn))
        cnt+=1; heapq.heappush(q,(score(m,s,p,T,n)+gen*40+random.random(),cnt,gen,fn,n,(re.findall(r', ways (\d{4})',l) or ['?'])[0]))
    return c
used={}; hold=0; SEEDS=[x for x in os.environ.get('SEEDS','').split(',') if x]
while time.time()<t_end and not os.path.exists(B+'local/log/%s.stop'%N):
    if os.path.exists(STOPF): time.sleep(5); t_end+=5; continue
    lk=open(LK,'a'); fcntl.flock(lk,fcntl.LOCK_EX); t0=time.time(); rep=[]
    if hold%3==0 and SEEDS:   # around given events: the play kept up to a random frame before it, a random sample of what follows, any event frame
        s=random.choice(SEEDS); n0=int(fx.search(s)[2]); back,w=random.choice([(600,1),(700,1),(800,1),(900,1),(1000,0),(1200,0)]); seed+=1; E=n0+random.choice([-60,0,60,120,180]); o,d=run(s,E,27,dict(ROOTAT=n0-back,GRP=64,SEED=seed,WAITS=w),'s%d'%seed); c=take(o,d,0,None); m=re.findall(r'\(ways missing 0-6: ([0-9 ]+)\)',o); rep.append('S back %d w%d to %d: %s'%(back,w,E,m[-1] if m else 'failed '+o[-200:].replace('\n','|')))
    elif hold%3==1 or not q:
        E=random.choice(EN); seed+=1; o,d=run(S0,E,27,dict(BEG=BEG,REP=3000,THIN=250,FULL=330,GRP=5000,SHUF=seed,SEED=seed,WAITS=0),'a%d'%seed); c=take(o,d,0,None); m=re.findall(r'\(ways missing 0-6: ([0-9 ]+)\)',o); rep.append('A to %d: %s'%(E,m[-1] if m else 'failed '+o[-200:].replace('\n','|')))
    else:
        while q and time.time()-t0<32 and not os.path.exists(STOPF):
            s,_,g,fn,n,wy=heapq.heappop(q); key=(n,wy,int(s)//3000)
            if used.get(key,0)>=(1 if s>=6000 else 2 if s>=3000 else 6): continue          # not for ever around the same event frame
            used[key]=used.get(key,0)+1
            for back,w,sec in(((800,int(W)+1,7),) if s>=6000 else ((1100,int(W)+1,10),(600,int(W)+2,6)) if s>=3000 else ((900,int(W),5),(1200,int(W)+1,14),(600,int(W)+1,5))):
                w=min(w,1); o,d=run(fn,n,sec,dict(ROOTAT=n-back,ONLY=1,GRP=64,WAITS=w),'b%d_%d'%(cnt,back)); c=take(o,d,g+1,fn); rep.append('B n%d s%.0f back %d w%d: %s'%(n,s,back,w,' '.join('m%dP%dx%d'%(*k,c[k]) for k in sorted(c))))
    fcntl.flock(lk,fcntl.LOCK_UN); lk.close(); hold+=1
    LOG.write(time.strftime('%H:%M:%S ')+'; '.join(rep)+' | queue %d\n'%len(q)); time.sleep(PAUSE)
LOG.write('end\n')
