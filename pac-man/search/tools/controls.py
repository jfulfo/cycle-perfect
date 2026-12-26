# controls.py GAME ALLC OUTPREFIX LEVEL:ENTRY...: controls of a game with several events; control n has the last n events missed (only the inputs around them, 9 entries each, are taken from the game with no event)
import sys
b=open(sys.argv[1],'rb').read(); a=open(sys.argv[2],'rb').read(); W=[tuple(map(int,x.split(':'))) for x in sys.argv[4:]]; N=len(W); assert len(a)==len(b)
for n in range(1,N+1):
    m=bytearray(b)
    for L,e in W[N-n:]: m[2*(e-3):2*(e+6)]=a[2*(e-3):2*(e+6)]
    open(sys.argv[3]+f'{n}.mov','wb').write(m); print(n,'missed on',[w[0] for w in W[N-n:]],sum(m[2*i:2*i+2]!=b[2*i:2*i+2] for i in range(len(b)//2)),'inputs changed')
