#!/usr/bin/env python3
"""Writes demo.gb, a tiny game typed in as bytes, and movies for it.

The game: a counter goes up every frame; pressing A sets it back to 0.  If it
reaches 40 the game is over for ever.  FF80 = counter, FF81 = game over flag,
FF82 = number of frames in which A was seen (mod 256).
usage: mkdemo.py OUTDIR
"""
import struct, sys, os
out = sys.argv[1]; os.makedirs(out, exist_ok=True)
rom = bytearray(32768)
rom[0x40] = 0xD9                                    # vblank: RETI
rom[0x100:0x104] = bytes([0x00, 0xC3, 0x50, 0x01])  # NOP; JP 0150
code = bytes([
    0x3E, 0x01, 0xE0, 0xFF,        # 0150 LD A,1    LDH (IE),A     vblank interrupt only
    0xAF, 0xE0, 0x0F,              # 0154 XOR A     LDH (IF),A
    0xE0, 0x80, 0xE0, 0x81,        # 0157 LDH (80),A  LDH (81),A
    0xE0, 0x82,                    # 015B LDH (82),A
    0x3E, 0x10, 0xE0, 0x00,        # 015D LD A,10   LDH (P1),A     look at the A..Start row
    0xFB,                          # 0161 EI
    0x76, 0x00,                    # 0162 HALT      NOP            wait for vblank
    0xF0, 0x00, 0x2F, 0xE6, 0x01,  # 0164 LDH A,(P1)  CPL  AND 1
    0x28, 0x08,                    # 0169 JR Z,0173
    0xAF, 0xE0, 0x80,              # 016B XOR A     LDH (80),A
    0xF0, 0x82, 0x3C, 0xE0, 0x82,  # 016E LDH A,(82)  INC A  LDH (82),A
    0xF0, 0x80, 0x3C, 0xE0, 0x80,  # 0173 LDH A,(80)  INC A  LDH (80),A
    0xFE, 0x28, 0x38, 0xE6,        # 0178 CP 40     JR C,0162
    0x3E, 0x01, 0xE0, 0x81,        # 017C LD A,1    LDH (81),A     game over
    0x18, 0xFE])                   # 0180 JR 0180
rom[0x150:0x150 + len(code)] = code
open(f'{out}/demo.gb', 'wb').write(rom)

def fnv(b):
    h = 0xcbf29ce484222325
    for x in b: h = ((h ^ x) * 0x100000001b3) & (2**64 - 1)
    return h
def watch(adr, reach, vals):
    s = bytearray(32)
    for v in vals: s[v // 8] |= 1 << (v % 8)
    return struct.pack('<HBB', adr, reach, 0) + bytes(s)
def movie(name, pre, loop, ws, h=None):
    b = b'GBFM' + struct.pack('<BBHIIQQ', 1, 0, len(ws), len(pre), len(loop), h or fnv(rom), 0)
    open(f'{out}/{name}', 'wb').write(b + b''.join(ws) + bytes(pre) + bytes(loop))
A = 0x10
ws = [watch(0xFF81, 0, [0]), watch(0xFF82, 1, [0x55])]
keys = [A if i % 16 == 4 else 0 for i in range(20 + 4096)]
movie('good.gbfm', keys[:20], keys[20:], ws)
bad = list(keys); bad[2004] = 0                     # one missed press: survives, but the count differs
movie('bad-one-press.gbfm', bad[:20], bad[20:], ws)
bad = list(keys); bad[2004] = bad[2020] = 0         # two in a row: game over
movie('bad-game-over.gbfm', bad[:20], bad[20:], ws)
movie('bad-short-loop.gbfm', keys[:20], keys[20:20 + 2048], ws)
movie('bad-reach.gbfm', keys[:20], keys[20:], ws[:1] + [watch(0xFF81, 1, [1])])
bad = list(keys); bad[2005] = 3                     # Right+Left
movie('bad-opposites.gbfm', bad[:20], bad[20:], ws)
movie('bad-rom-hash.gbfm', keys[:20], keys[20:], ws, h=12345)
b = open(f'{out}/good.gbfm', 'rb').read(); open(f'{out}/bad-truncated.gbfm', 'wb').write(b[:-1])
