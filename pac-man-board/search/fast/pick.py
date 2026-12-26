# pick.py OUT PATTERN...: records of ev/o.* whose name holds one of the patterns
import sys,glob,struct
o=open(sys.argv[1],'wb'); c=0
for f in sorted(glob.glob('ev/o.*')):
    d=open(f,'rb').read(); i=0
    while i+136<=len(d):
        nm=d[i:i+120].split(b'\0')[0].decode(); n=struct.unpack('<i',d[i+132:i+136])[0]; r=d[i:i+136+n]; i+=136+n
        if any(p in nm for p in sys.argv[2:]): o.write(r); c+=1
print(c)
