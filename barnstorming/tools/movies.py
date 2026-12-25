# Writes Barn/Movies.lean from runs/igt912.input and runs/short913.input. Run in the project folder.
out=["import Barn.Rules","/-! The two movies, frame by frame, as runs of equal frames (made from `runs/*.input` by `tools/movies.py`). -/","namespace Barn","",
"/-- Runs of equal frames. -/","def expand : List (Nat × Keys) → Movie","  | [] => []","  | (n, k) :: l => List.replicate n k ++ expand l",""]
for name in ('igt912','short913'):
    rows=[l.strip() for l in open('runs/%s.input'%name) if l.startswith('|')]
    runs=[]
    for l in rows:
        c,p,q=l.strip('|').split('|')
        assert q=='.....' and c[1:3]=='..' and c[4]=='.' and p[2:4]=='..'
        k=[n for n,b in (('reset',c[0]!='.'),('togLeft',c[3]!='.'),('up',p[0]!='.'),('down',p[1]!='.'),('button',p[4]!='.')) if b]
        t='{'+', '.join(x+' := true' for x in k)+'}'
        if runs and runs[-1][1]==t: runs[-1][0]+=1
        else: runs.append([1,t])
    out.append('/-- `runs/%s.bk2` -/'%name); out.append('def %s : Movie := expand ['%name)
    line='  '
    for i,(n,t) in enumerate(runs):
        x='(%d, %s)'%(n,t)+(', ' if i<len(runs)-1 else ']')
        if len(line)+len(x)>118: out.append(line.rstrip()); line='  '
        line+=x
    out+= [line,'','theorem %s_length : %s.length = %d := by decide +kernel'%(name,name,len(rows)),'']
out.append('end Barn')
open('Barn/Movies.lean','w').write('\n'.join(out)+'\n')
