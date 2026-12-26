#!/usr/bin/env python3
# auton3.py prefix first n SH vfrom runs.. : generations for the new program (NP=1). Frames f are counted without the pause (absolute = f + SH). Lead-in changes between absolute frame vfrom and 3460+SH+DC. Stops at an ending found by judge2.
import re,sys,subprocess,os,random,glob,time
pre,first,n,SH,VF=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]); runs=sys.argv[6:]
E=os.environ; W=E.get('W','50000'); NW=E.get('NW','60000'); SEED=int(E.get('SEED','9000')); DC=int(E.get('DC','0')); base=dict(E,NP='1',KEEP='3')
FR=[tuple(map(int,q.split(':'))) for q in E.get('FR','3482:1,3481:1,3480:2,3479:2,3478:1,3477:1,3476:1,3475:1,3474:1,3472:1,3469:1').split(',')]
def depths(r):
    d={}
    try:
        for l in open(r+'.log'):
            m=re.match(r'frame (\d+): (\d+) chains.*?deepest (\d+)',l)
            if m: d[int(m[1])-SH]=int(m[3])
    except FileNotFoundError: pass
    return d
for g in range(first,first+n):
    t=f'{pre}{g}'; par=E.get('XP','').split()
    for f,cnt in FR:
        for k,_,r in sorted(((depths(r).get(f,0),-i,r) for i,r in enumerate(reversed(runs)) if os.path.exists(f'{r}_f{f+SH}.ev')),reverse=True)[:cnt]:
            q=f'{r}_f{f+SH}.ev'
            if k>=max(12,5*(f-3466)) and q not in par: par.append(q); print(g,'parent',q,k,flush=True)
    sf={}
    for r in runs[-2:]:
        for l in open(r+'.log') if os.path.exists(r+'.log') else []:
            m=re.match(r'SAFE frame (\d+) depth (\d+)',l)
            if m: sf[(r,int(m[1]))]=int(m[2])
    ss=[]
    for lo,hi in ((3490,3499),(3486,3489),(3482,3485),(3478,3481)):
        z=sorted(((k,f,r) for (r,f),k in sf.items() if lo<=f<=hi),reverse=True)
        if z: ss.append(f'{z[0][2]}_s{z[0][1]}.ev'); print(g,'harmless parent',ss[-1],z[0][0],flush=True)
    par=ss+par; par=par[:12]; os.makedirs('G'+t,exist_ok=True); ps=[]
    for i,q in enumerate(par):
        while sum(p.poll() is None for p in ps)>=6: time.sleep(0.5)
        ps.append(subprocess.Popen(['nice','-n','15',E.get('VARSH','./varsh'),E.get('ROM','contra.nes'),E.get('STARTS','contra.starts'),q,str(3460+SH+DC),str(VF),f'G{t}/v{i}',str(12000//len(par))],env=dict(base,RND='40000',ANY=str(SEED+g*31+i),GE='0',LF=str(3484+SH)),stdout=subprocess.DEVNULL))
    for p in ps: p.wait()
    a=glob.glob(f'G{t}/*.ev'); random.seed(g); random.shuffle(a); open(f'G{t}.txt','w').write('\n'.join(a))
    env=dict(base,LB=E.get('LB','1'),LF=str(3484+SH),OF=str(3465+SH),T0=E.get('T0',str(3478+SH)),OPENF=str(3459+SH+DC),TF=str(3483+SH),KC='400',NZ='4',KP='60',PW=E.get('PW','3'),W1='2.5',HF='4',GS='150',WPB='1',KA=E.get('KA','300'),RF=str(int(E.get('RF0','3469'))+SH),XB='0',X2B='0')
    vin=' '.join(E.get('XV','').split()+[f'{pre}{h}.v' for h in range(max(1,g-6),g)]); vin=' '.join(q for q in vin.split() if os.path.exists(q) and os.path.getsize(q)>0); env['LV']=E.get('LV','1') if vin else '0'; env['VIN']=vin
    if not vin: env.pop('VIN')
    with open(t+'.log','w') as o: subprocess.run(['nice','-n','15','./'+E.get('PROG','beamp23'),E.get('ROM','contra.nes'),E.get('STARTS','contra.starts'),str(SEED+g*13),E.get('P','6'),NW,W,str(3466+SH+DC),str(int(E.get('EF','3494'))+SH),t,f'@G{t}.txt'],env=env,stdout=o,stderr=o)
    runs.append(t); d=depths(t); print(t,'variants',len(a),' '.join(f'{f}:{d.get(f,0)}' for f in range(3462,3492)),flush=True)
    print(t,'WILD',[l.strip() for l in open(t+'.log') if l.startswith('WILD')],flush=True)
    fs=sorted(glob.glob(f'{t}_wild0[37]*.ev'))
    if fs:
        good=[]; out=[]
        for i in range(0,len(fs),100):
            r=subprocess.run(['nice','-n','15','./judge2',E.get('ROM','contra.nes'),E.get('STARTS','contra.starts')]+fs[i:i+100],capture_output=True,text=True).stdout.splitlines(); out+=r; good+=[l for l in r if 'REACHED' in l]
        open(t+'.judge','w').write('\n'.join(out)+'\n'); print(t,'landings',len(fs),'good',len(good),good[:5],flush=True)
        if good: print('ENDING REACHED',flush=True); break
