# Real time of the published run: pictures of each fight (clock running, clock standing while nobody is down, counts) and between the fights.
f=open('local/tas/all.ram','rb').read(); N=len(f)//2050
N_="Joe Kaiser Honda1 Don1 Hippo Tiger Bull1 Honda2 Soda Bull2 Don2 Sandman Macho Tyson".split()
A=lambda i,a:f[i*2050+a]
clk=lambda i:(A(i,0x302),A(i,0x304),A(i,0x305),A(i,0x306),A(i,0x307))
bells=[i for i in range(1,N) if A(i,0)==1 and A(i,4)==0xFF and A(i,0x300)==1 and A(i-1,0x300)==0]
prevkd=0; T=[0]*6
print('fight | before bell: fight over->card | card->bell | running | standing, both up | counts after knockdowns 1,2 | last knockdown->fight over')
for n,b in enumerate(bells):
    e=b
    while e<N and A(e,0)==1: e+=1
    kd=[i for i in range(b+1,min(e,N)) if A(i,0x398)==0 and A(i-1,0x398)]; last=kd[-1] if kd else N-1
    run=stand=0; cnt=[]; c=0
    for i in range(b+1,last+1):
        if clk(i)!=clk(i-1): run+=1; 
        elif A(i,0x398)==0 or (cnt and c): pass
        else: stand+=1
    ups=[]
    for k in kd[:-1]:
        j=k
        while clk(j+1)==clk(j): j+=1
        ups.append(j-k)
    stand=last-b-run-sum(ups)
    card=b
    while card>0 and A(card-1,0)==1 and A(card-1,0x300)==0 : card-=1
    print('%-7s| %5d | %5d | %5d | %4d | %s | %d'%(N_[A(b,1)],card-prevkd,b-card,run,stand,ups,(e-last) if e<N else 0)); prevkd=e
    for q,x in enumerate((card-(prevkd if 0 else 0),)): pass
    T[0]+=b-card; T[1]+=run; T[2]+=stand; T[3]+=sum(ups); T[4]+=(e-last) if e<N else 0
print('sums: card to bell %d, running %d, standing %d, counts %d, after last knockdown %d'%tuple(T[:5]))
