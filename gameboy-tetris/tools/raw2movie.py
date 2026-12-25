#!/usr/bin/env python3
"""raw2movie.py ROM KEYS OUT [LOOPFRAMES]: wrap raw joypad bytes (one per frame) as a GBFM movie."""
import struct, sys
rom = open(sys.argv[1], 'rb').read(); keys = open(sys.argv[2], 'rb').read()
L = int(sys.argv[4]) if len(sys.argv) > 4 else 1
h = 0xcbf29ce484222325
for x in rom: h = ((h ^ x) * 0x100000001b3) & (2**64 - 1)
open(sys.argv[3], 'wb').write(b'GBFM' + struct.pack('<BBHIIQQ', 1, 0, 0, len(keys) - L, L, h, 0) + keys)
