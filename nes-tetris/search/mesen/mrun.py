# Runs one Lua script in a copy of Mesen of your own, with its own cfg.   usage: WORK=folder MESEN=folder mrun.py SCRIPT TAG key=value...
# WORK: holds your dump as t.nes and the movies, and gets the outputs; MESEN: folder with Mesen.exe 2.1.1 and settings.json (from here) beside it
# e.g. mrun.py trace.lua a input=movie.bin out=mesen.txt frames=20000        then cmp.py mesen.txt OUTPUT-OF-nmitrace
import sys,subprocess,os,time
H=os.path.dirname(os.path.abspath(__file__)); W=os.environ["WORK"].replace("\\","/").rstrip("/"); M=os.environ["MESEN"]
script,tag=sys.argv[1:3]; kv=dict(a.split('=',1) for a in sys.argv[3:] if not a.startswith('--')); ex=[a for a in sys.argv[3:] if a.startswith('--')]
c="return { "+", ".join('%s=%s'%(k,v if v.lstrip('-').isdigit() else '"%s"'%v) for k,v in kv.items())+' }\n'
open(f"{W}/cfg_{tag}.lua","w").write(c); s=open(f"{H}/{script}").read().replace('"SCRIPTDIR/"',f'"{W}/"').replace('dir .. "cfg.lua"',f'dir .. "cfg_{tag}.lua"'); L=f"{W}/run_{tag}.lua"; open(L,"w").write(s)
t=time.time(); p=subprocess.run([f"{M}/Mesen.exe","--testRunner","--timeout=36000",*ex,f"{W}/t.nes",L],cwd=M,capture_output=True,text=True); print(tag,"exit",p.returncode,"%.0fs"%(time.time()-t))
