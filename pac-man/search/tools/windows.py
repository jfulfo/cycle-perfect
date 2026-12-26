# windows: ARITHMETIC. For a chain of events (level, fruit eaten 1/0, given up before, extra after) the allowed dots at each event, the others fixed.
src=open('tools/twohits.py').read(); exec(src[:src.index('def run(')])
def ch(name,C):
    s=0;a=0;r=(0,0); print(name)
    for L,e,g,x in C:
        A=bt(r,a,L); base=P[L]+s+(F[L] if e else 0)+640; ok=g in A
        ds=[d for d in range(58,144) if 9800<=(base+10*(d-1)-g)%10000<=9990]
        print(f'  level {L} fruit {"eaten" if e else "on/not yet"} dots {ds[0] if ds else None}-{ds[-1] if ds else None} give up before {g}{"" if ok else " IMPOSSIBLE"}, more ghosts after +{x}')
        s+=4600+x-g; a=L; r=(2,1 if e else 2)
    print('  total',3333360+s)
ch('A five',((9,1,300,0),(12,0,0,400),(15,1,0,400),(16,1,0,0),(18,1,1600,1200)))
ch('B seven',((8,1,2600,0),(9,0,0,400),(12,0,2800,1200),(13,1,1600,1200),(15,0,0,1200),(16,0,0,1200),(18,0,3000,1200)))
ch('C six',((9,1,100,0),(12,0,0,1200),(13,1,1600,1200),(15,0,0,400),(16,0,0,400),(18,0,1600,1200)))
