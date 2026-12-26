import sys
a=open(sys.argv[1]).read().split("\n"); b=open(sys.argv[2]).read().split("\n"); n=0; bad=0; first=None
for x,y in zip(a,b):
    if not x or not y: break
    n+=1
    if x!=y:
        bad+=1
        if first is None: first=(x,y)
print(sys.argv[1],"lines",len(a)-1,len(b)-1,"compared",n,"different",bad,"first",first)
