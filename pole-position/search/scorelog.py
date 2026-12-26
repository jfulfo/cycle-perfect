"""Second, independent way to the score: adds a MAME log of all additions as plain whole numbers (1/100 point).
Log lines: frame, points in 1/100, MAME's total after it (hex), game state. Splits the sum into its parts."""
import sys
s=0; P={}
for l in open(sys.argv[1]):
    f,q,after,st=l.split(); q=int(q); s+=q
    k={'3/4':'distance, qualifying lap','3/5':'distance, qualifying lap','3/6':'qualifying bonus','3/8':'distance, race','3/9':'distance, race','3/10':'distance, race'}.get(st,'state '+st)
    if q==20000 and st=='3/12': k='seconds left x 200'
    if q==20000 and st in('3/5','3/6'): k='pole or qualifying bonus'
    if q==5000: k='cars x 50'
    n,t=P.get(k,(0,0)); P[k]=(n+(q>0),t+q)
for k,(n,t) in P.items(): print(f'  {k:28} {t//100:6}.{t%100:02}  ({n} additions)')
print(f'  plain sum {s//100}.{s%100:02}, shown by a correct machine as {s//1000*10}; MAME ended at {after[:-2].lstrip("0")}.{after[-2:]}')
