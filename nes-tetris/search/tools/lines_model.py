# Model of the A-type line counter and level counter, from the machine code.
# lines low byte: BCD 00-99. lines high byte: plain binary, wraps at 256.
# The level rises when the units digit is 0 and (level - G) has bit 7 set, G = (hi&15)*16 + tens.
import sys
def step(lo,hi,lv):
    lo=(lo+1)&255
    if (lo&15)>=10:
        lo=(lo+6)&255
        if (lo&0xF0)>=0xA0: lo&=15; hi=(hi+1)&255
    if lo&15==0:
        G=((hi<<8|lo)>>4)&255
        if (lv-G)&0x80: lv=(lv+1)&255
    return lo,hi,lv
for start in range(20):
    s=(0,0,start); seen={}; n=0; ups=[]
    while s not in seen:
        seen[s]=n; t=step(*s); n+=1
        if t[2]!=s[2]: ups.append((n,t[2]))
        s=t
    print("start",start,"enters cycle at line",seen[s],"cycle length",n-seen[s],"state",s)
    if start in (0,18,19):
        prev=0; pl=start; longs=[]
        for a,l in ups+[(n,None)]:
            if a-prev!=10: longs.append((prev,pl,a-prev))
            prev=a; pl=l
        print("   (from line, level, lasts) not 10:",longs[:40],len(longs))
        print("   wraps to level 0 at lines", [a for a,l in ups if l==0])
