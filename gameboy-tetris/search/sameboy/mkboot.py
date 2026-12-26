#!/usr/bin/env python3
"""Make dmgtime_boot.bin: SameBoy's own open-source DMG boot ROM with the scroll/wait part replaced by plain delay
loops, so that (1) the LCD is switched on and (2) the cartridge starts in the same M-cycles as on a real DMG
(66,617 and 5,860,081, both plus 16,384 = one full turn of the divider, because this set-up code is 286 M-cycles slower; counts from ../../tools/boot_timing.py). No Nintendo code. usage: mkboot.py IN OUT D1n D1nop K N D2n D2nop"""
import sys
b=bytearray(open(sys.argv[1],'rb').read()); p=list(map(int,sys.argv[3:9])); assert len(b)==256
s=b.index(bytes.fromhex('3E1EE042')); e=b.index(bytes.fromhex('21B001E5F1'))
snd=b.index(bytes.fromhex('3E83CD')); call=b[snd+2:snd+5]
def d(n,nop): return bytes([6,n,5,0x20,0xFD])+bytes(nop)
w=lambda n,nop: bytes([1,n&255,n>>8,0x0B,0x78,0xB1,0x20,0xFB])+bytes(nop)
c =bytes.fromhex("AFE0423EFCE047")+w(p[0],p[1])+bytes.fromhex('3E91E040')          # SCY=0 BGP=FC, wait, LCDC=91
c+=b'\x3E\x83'+call+b'\x3E\xC1'+call                                               # the two notes
c+=bytes([0x1E,p[2],0x01,p[3]&255,p[3]>>8,0x0B,0x78,0xB1,0x20,0xFB,0x1D,0x20,0xF5])+d(p[4],p[5])
assert len(c)<=e-s,(len(c),e-s)
f=e-s-len(c)-2; assert f>=0
b[s:e]=c+bytes([0x18,f])+bytes(f); open(sys.argv[2],"wb").write(b)
