# pair14: ARITHMETIC. The chain of 3,368,860 plus a pair on level 14 at ANY dots: first hit at dot dt (second energizer), first fruit eaten between the hits, x1 more ghosts' points after the first hit, second hit at d2 (fourth energizer), x2 after it.
import sys
sys.argv=['x','8','1']; b=open('tools/bestr.py').read(); exec(b[:b.index('X=[0,400,1200]')])
def win(z): return 9800<=z%10000<=9990
# state after level 13 of the chain: total against perfect +4300+5800+3000 (level 13's own -1,600 given on 12 included)
s=13100; R={}
tail={0:0,400:0}
for x1 in (0,400,1200):
  for dt in range(40,125):
    for g in sorted(bt((2,1),13,14)):
      B=P[14]+s-g+10*(dt-1)+640
      if not win(B): continue
      for x2 in (0,400,1200):
        e=s-g+4600+x1+7000+x2      # after level 14
        ok=False
        for g15 in sorted(bt((0,1),14,16)):
          b1=P[16]+e-g15+10*77+640
          if win(b1) and win(b1+10050+1200+F[16]+3050+10*61):
            e16=e-g15+4600+1200+7000
            b3=P[18]+e16+10*77+640
            if win(b3) and win(b3+10050+1200+F[18]+3050+10*61): ok=True; t=e16+4600+1200+7000; break
        if ok:
          w=[d for d in range(max(dt+10,100),164) if win(B+10050+x1+F[14]+3050+10*(d-dt-2))]
          if w: R.setdefault((3333360+t,x1,x2,g,g15),[]).append((dt,w[0],w[-1]))
      break
for k in sorted(R,reverse=True): print(k,' '.join(f'{a}:{b}-{c}' for a,b,c in R[k]))
