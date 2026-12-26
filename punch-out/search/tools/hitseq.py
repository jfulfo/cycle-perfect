#!/usr/bin/env python3
"""Every loss of health of the opponent in a run's memory file: picture, clock step, health, stars, hearts, his act, Mac's act, spacing. usage: hitseq.py RAM FIGHT"""
import sys
d=open(sys.argv[1],'rb').read(); K=int(sys.argv[2]); N=len(d)//2050; p=None; lc=0
for i in range(N):
    r=d[2050*i:2050*i+1024]
    if r[0]!=1 or r[1]!=K: continue
    inc=r[0x308]<<8|r[0x309]
    if not inc: continue
    c=round((((r[0x302]*60+r[0x304]*10+r[0x305])*100+r[0x306])*256+r[0x307])/inc)
    if p and (r[0x398]!=p[0x398] or r[0x342]!=p[0x342] or r[0x391]!=p[0x391]):
        print('pic %6d clock %5d (+%3d) his health %3d -> %3d  stars %d  Mac %3d  hearts %d%d  his act %02X/%02X  mac act %02X'%(i+1,c,c-lc,p[0x398],r[0x398],r[0x342],r[0x391],r[0x321],r[0x322],r[0x90],r[0x91],r[0x50]))
        if r[0x398]!=p[0x398]: lc=c
    p=r
