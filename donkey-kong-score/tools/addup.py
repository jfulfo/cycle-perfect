# addup.py awards.txt : adds the awards as plain whole numbers and compares with the score memory before every award and at the end, roll-overs included
import sys
tot=0; bad=0; n=0; kinds={}; rolls=0; closed=False
for l in open(sys.argv[1]):
    w=l.split(); end=w[0]=="end"; mem=int(w[2])
    if mem!=tot%1000000: bad+=1; print("DIFFERENCE at frame",w[1] if end else w[0],"memory",mem,"sum",tot)
    if end: closed=True; break
    a=int(w[1])
    if a not in (1,3,5,8): bad+=1; print("unexpected award",l)
    if (tot+100*a)//1000000>tot//1000000: rolls+=1
    tot+=100*a; n+=1; kinds[100*a]=kinds.get(100*a,0)+1
print(f"{n} awards {dict(sorted(kinds.items()))}: {tot} points awarded, {rolls} roll-overs, the digits must show {tot%1000000:06d}; comparisons that differ: {bad}; log complete: {closed}")
sys.exit(bool(bad) or not closed)
