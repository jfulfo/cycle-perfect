#!/usr/bin/env python3
"""Where are the divider and the PPU when the DMG boot ROM hands over?

This is NOT the boot ROM and contains none of its bytes.  It adds up the
M-cycles of the boot program's published control flow (clear VRAM, unpack logo,
scroll it down while counting vblanks by polling LY, compare logo, checksum),
using the LY timing that mooneye's lcdon_timing-GS measures: after the write
that turns the LCD on, line 0 is one M-cycle shorter, then 114 per line.

The divider at hand-over is known independently from mooneye boot_div-dmgABCmgb
(0xABCC).  If the count below reproduces it, the PPU position it predicts for
the same moment can be believed too.
"""
t = 0
def c(*n):
    global t
    t += sum(n)
c(3, 1, 3)                              # SP, A=0, HL=9FFF
c(*[2 + 2 + 3] * 0x2000); c(-1)         # clear 9FFF..8000
c(3, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2)      # sound set-up
c(2, 3)                                 # BGP
c(3, 3)
half = 2 + (4 + 2 + 1 + 3 + 2 + 1 + 1 + 3) * 4 - 1 + 2 + 2 + 2 + 2 + 4
for i in range(48):                     # unpack one header byte into 2 half tiles
    c(2, 6, 1 + half, 6, half, 2, 1, 2, 3)
c(-1)
c(3, 2, *[2 + 2 + 2 + 2 + 1 + 3] * 8, -1)   # (R) tile
c(2, 4, 3)                              # map entry 19
a, n = 0x19, None                       # two rows of 12 map entries
done = False
while not done:
    c(2)
    n = 12
    while True:
        a -= 1; c(1)
        if a == 0: c(3); done = True; break
        c(2, 2, 1); n -= 1
        if n: c(3)
        else: c(2, 2, 3); break
c(1, 2, 1, 3, 2, 3)                     # SCY=64, LCDC=91: the write is the last M-cycle
on = t                                  # after this many M-cycles the LCD is on
def pos(at):                            # (line, cyc) seen by an access in M-cycle number `at` (1-based)
    x = at - on + 1
    return (x // 114) % 154, x % 114
def ly(at):
    l, cy = pos(at)
    return 0 if l == 153 and cy else l
c(1)
b, d, h = 1, 0x64, 0
while True:
    c(2)                                # E=2
    for e in range(2):
        c(2)                            # C=0C
        for k in range(12):
            while True:
                c(3); hit = ly(t) == 144; c(2)
                if hit: c(2); break
                c(3)
            c(1, 3 if k < 11 else 2)
        c(1, 3 if e == 0 else 2)
    c(2, 1, 1, 2, 2); h = (h + 1) & 255
    if h == 0x62: c(3, 1, 2, 1, 2, 2)
    else:
        c(2, 2, 2)
        if h == 0x64: c(2, 1, 2, 1, 2, 2)
        else: c(3)
    c(3, 1, 3, 1); d = (d - 1) & 255
    if d: c(3); continue
    c(2, 1); b -= 1
    if b: c(3); break
    b = 0
    c(2, 2, 3); d = 0x20
# logo comparison and header checksum
c(3, 3, *[2 + 2 + 2 + 2 + 2 + 1 + 2 + 3] * 48, -1)
c(2, 1, *[2 + 2 + 1 + 3] * 0x19, -1, 2, 2, 2, 3)
print(f"M-cycles from the boot ROM's first fetch to the cartridge's: {t}")
print(f"divider if it was 0 at the first fetch: {4 * t & 0xffff:04X}  (boot_div says ABCC)")
l, cy = pos(t + 1)
print(f"an access in the first cartridge M-cycle sees line {l}, M-cycle {cy} (dot {4 * cy})")
