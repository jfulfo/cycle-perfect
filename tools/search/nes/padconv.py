# padconv.py : buttons of a BizHawk movie (.bk2) to the files of the search programs, and back to a text log. Written for this collection.
#   padconv.py MOVIE.bk2 OUT.inp    two bytes per frame: controller 1, controller 2
#   padconv.py MOVIE.bk2 OUT.ev     five bytes per frame: controller 1, controller 2, three zeros (contra/search)
#   padconv.py FILE.inp|FILE.ev OUT.txt    one line per frame as in a BizHawk Input Log
# Bits: Up 8, Down 4, Left 2, Right 1, Start 10, Select 20, B 40, A 80 (hexadecimal).
import sys,zipfile
BIT=dict(zip('UDLRSsBA',(8,4,2,1,0x10,0x20,0x40,0x80)))
def read(fn):
    if fn.endswith('.bk2'):
        out=[]
        for l in zipfile.ZipFile(fn).read('Input Log.txt').decode('utf-8-sig').splitlines():
            if l.startswith('|'):
                p=l.strip('|\r').split('|')[1:]; out.append([sum(BIT[c] for c in (p+['','' ])[i] if c in BIT) for i in (0,1)])
        return out
    d=open(fn,'rb').read(); w=5 if fn.endswith('.ev') else 2
    return [[d[i],d[i+1]] for i in range(0,len(d)-w+1,w)]
if __name__=='__main__':
    if len(sys.argv)!=3: sys.exit('padconv.py IN OUT')
    x=read(sys.argv[1]); o=sys.argv[2]; f=lambda b:''.join(c if b&BIT[c] else '.' for c in 'UDLRSsBA')
    if o.endswith('.txt'): open(o,'w').write(''.join(f'|..|{f(a)}|{f(b)}|\n' for a,b in x))
    else: open(o,'wb').write(b''.join(bytes((a,b))+(b'\0\0\0' if o.endswith('.ev') else b'') for a,b in x))
    print(len(x),'frames')
