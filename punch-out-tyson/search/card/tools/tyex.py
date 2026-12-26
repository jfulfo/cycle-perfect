# Ways out of the counts: python3 -I tools/tyex.py FILE   (which places differ, how many without $1E)
import sys,struct,collections
def key():
    f=open('local/x/key','rb'); n=struct.unpack('<I',f.read(4))[0]; K=struct.unpack('<%dH'%n,f.read(2*n)); held={0x399,0x392,0x323,0x324,0x321,0x322,0x390,0x341}; return [k for k in K if k not in held]
if __name__=='__main__':
    K=key(); W=(len(K)+8)//8*8; b=open(sys.argv[1],'rb').read(); L=[b[i:i+W] for i in range(0,len(b),W)]; i1=K.index(0x1E)+1
    for t in (0,1):
        E=[x for x in L if x[0]&1==t]
        if not E: continue
        N={x[:i1]+b'\0'+x[i1+1:] for x in E}; print('Tyson' if t else 'Mac',len(E),'ways out,',len(N),'without $1E')
        z=collections.Counter(x[i1] for x in E); print(' $1E: 0 in %d, %d other values'%(z[0],len(z)-(0 in z)))
        for i,k in enumerate(K):
            c=collections.Counter(x[i+1] for x in N)
            if len(c)>1: print('  %03X:'%k,' '.join('%02X=%d'%y for y in sorted(c.items())))
