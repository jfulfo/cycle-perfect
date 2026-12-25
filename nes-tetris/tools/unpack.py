"""Do the packed buttons in a data folder spell the movie?  usage: python3 tools/unpack.py local/NAME MOVIE E    (E: end of the loop)
The theorem speaks about the packed buttons; this says that they are the file that the other checks have played."""
import sys,glob,struct,hashlib
d,m,E=sys.argv[1],sys.argv[2],int(sys.argv[3]); a,b,k=map(int,open(d+'/meta.txt').read().split()[:3]); out=hashlib.sha256(); n=0
for p,f in enumerate(sorted(glob.glob(d+'/inp*.bin'),key=lambda f:int(f.split('inp')[-1][:-4]))):
    s=open(f,'rb').read(); o=struct.unpack_from(f'<{k+1}I',s,32); i=o[0]; e=o[k]; r=[]
    while i<e:
        c=s[i]; i+=1; l=(c&7)+1
        if l==8: l=8+s[i]; i+=1
        r.append(s[c>>3:(c>>3)+1]*l)
    r=b''.join(r); out.update(r); n+=len(r)
x=open(m,'rb').read()[:E]; ok=n==len(x)==E and out.digest()==hashlib.sha256(x).digest()
print(f'{n} pictures in {p+1} files, movie has {len(x)} up to {E}: '+('SAME' if ok else 'DIFFERENT')); sys.exit(not ok)
