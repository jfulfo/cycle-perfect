# RAM at each picture edge: core against mine (tile, colour, work RAM), allowing for the core's V edge lying 4 clocks before mine
import sys
a=open(sys.argv[1]+'/ram.out','rb').read(); b=open(sys.argv[1]+'/mine.ram','rb').read(); n=min(len(a),len(b))//4096
for s in (-2,-1,0,1,2):
    d=[]
    for k in range(3,n-3):
        x=a[k*4096:k*4096+4096]; y=b[(k+s)*4096:(k+s)*4096+4096]; d.append(sum(p!=q for p,q in zip(x,y)))
    print('shift',s,d)
