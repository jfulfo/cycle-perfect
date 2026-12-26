# chainng.py SECS PROCS TAG MAXROOMS visited(comma) files... : runs ex room after room; prefers rooms 1xx after stage 0
import subprocess,sys,os,re,glob
secs,procs,tag,mx=sys.argv[1:5]; vis=[x for x in sys.argv[5].split(',') if x]; files=sys.argv[6:]
os.chdir(os.path.dirname(os.path.abspath(__file__)))
for step in range(int(mx)):
    env=dict(os.environ,EXPB='1',AVOID=','.join(vis)); tries=0; s=float(secs)
    while True:
        o=subprocess.run(['nice','-n','15','./ex',os.environ.get('ROM','cv3.nes'),str(s),procs,'ng/%s%02d'%(tag,step)]+files,capture_output=True,text=True,env=env).stdout
        open('ng/%s%02d.log'%(tag,step),'w').write(o)
        r0=re.search(r'room (\w{3}) frames (\d+)',o); outs=re.findall(r'OUT (\S+)_(\w{3})_1\.inp frames (\d+) hp (\w\w) hearts (\w\w) sub (\w\w)',o); 
        print('step',step,'from',r0.group(1) if r0 else '?',r0.group(2) if r0 else '','->',[(x[1],x[2],'hp',x[3],'h',x[4],'w',x[5]) for x in outs],re.search(r'states \d+.*',o).group(0) if 'states' in o else o[-300:],flush=True)
        for l in o.split('\n'):
            if l.startswith('trip') : print('   ',l)
        if outs or tries>=2: break
        tries+=1; s*=3; print('   ',[l for l in o.split('\n') if l.startswith('page.boss') or l.startswith('other')],flush=True)
    if not outs: break
    if r0: vis.append(r0.group(1))
    if '132' in [x[1] for x in outs]: print('REACHED 1-3-2'); break
    pref=[x for x in outs if x[1][0]=='1'] or [x for x in outs if x[1][0]=='0'] or outs
    # the exit that is furthest on
    n=max(pref,key=lambda x:x[1]); print('    take',n,flush=True); files=sorted(glob.glob('%s_%s_*.inp'%(n[0],n[1])))
print('visited',','.join(vis),'next files',files)
