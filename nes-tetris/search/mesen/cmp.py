import sys
a=open(sys.argv[1]).read().split('\n'); b=open(sys.argv[2]).read().split('\n'); n=min(len(a),len(b))-1; d=[0]*5; first=[None]*5
for i in range(n):
    x=a[i].split(); y=b[i].split()
    for j in range(1,5):
        if x[j]!=y[j]:
            d[j]+=1
            if first[j] is None: first[j]=(i+1,x,y)
print("interrupts compared",n,"differences: cycle",d[1],"address",d[2],"stack",d[3],"ram",d[4]); print("first:",[f for f in first if f])
