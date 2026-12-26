# COMPUTED: heights a spiker can leave when killed on its way in: start F0.lo (lo multiple of 8), speed per wave (READ tables); plus chips.
import collections
def spd(w):
    a = -81-3*(w-17) if 17<=w<=25 else -99-3*(w-26) if w<=32 else -108-3*(w-33) if w<=39 else -110-(w-40) if w<=48 else -120-(w-49)
    b = 0 if w<=20 else -48 if w<=32 else -40 if w<=48 else -48
    return -8*(a+b)
D={20:0xE0,21:0xD8,22:0xD4,23:0xD0,24:0xC8,25:0xC0,26:0xB8,27:0xB0,28:0xA8,29:0xA0,30:0xA0,31:0xA0,32:0xA8}
G={0x20}|{0x1e+9*k for k in range(24)}          # full chips
S=[tuple(int(x,16) for x in l.split()[1:]) for l in open('variants.txt')]
def kills(v): return {(0xf000+lo-v*n)>>8 for lo in range(0,256,8) for n in range(1,60) if (0xf000+lo-v*n)>>8>=0x20}
if __name__=="__main__":
    print("wave 32 speed %04X"%spd(32), "reach 95:",0x95 in kills(spd(32)),"6E:",0x6e in kills(spd(32)),"A6:",0xa6 in kills(spd(32)))
    print("wave speed heights  95? 60?  complete sets, by base")
    for w in range(20,65):
        if w in(33,34,43): continue
        K=kills(spd(w))|G|({D[w]} if w in D else set())
        ok=[p for p in S if all(x in K for x in p)]
        print(w,"%04X"%spd(w),len(kills(spd(w))),0x95 in K,0x60 in K,len(ok),dict(collections.Counter("%02X"%p[7] for p in ok)))
