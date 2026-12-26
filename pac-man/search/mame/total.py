# total.py EV: full score from MAME's own log (hash.lua writes score, lives, level at every change of level, lives or mode); a drop means one wrap at 1,000,000
import re,sys
tot=0;last=None;wr=0;rows=[]
for l in open(sys.argv[1]):
    m=re.match(r'(?:end )?(\d+) score (\d{6}) lives (\d+) level (\d+)(?: mode (\d+))?',l)
    if not m or (m[5] and m[5]!='3' and not l.startswith('end')) : continue
    s=int(m[2]); 
    if int(m[1])<1000: continue
    if last is None: last=0
    if s<last: wr+=1
    last=s; rows.append((int(m[1]),wr*1000000+s,int(m[3]),int(m[4])))
seen={}
for f,t,lv,L in rows: seen.setdefault(L,(f,t,lv))
exp=[100,300,500,500,700,700,1000,1000,2000,2000,3000,3000]+[5000]*300
bad=[]
for L in range(1,256):
    if L+1 in seen and L in seen:
        d=seen[L+1][1]-seen[L][1]; e=2600+2*exp[L-1]+(12000 if L<=16 or L==18 else 0)
        if d!=e: bad.append((L,d,e))
print('wraps',wr,'full score at the end',rows[-1][1],'frame',rows[-1][0]); print('levels whose points differ from a perfect level:',bad)
