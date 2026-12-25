# GBFM: Game Boy "forever movie" format, version 1

Changes (the byte format is still version 1; every old movie stays valid and means the same):
* 2026-12-24: added "Sub-M-cycle phase", which spells out when within an M-cycle DIV, LY and
  interrupts are sampled. It clarifies the power-on state below and does not change it.
* 2026-12-24 (later): corrected that section: *every* interrupt source, not only timer and serial,
  is acted on one M-cycle before a read of IF shows it. The byte format and old movies are unaffected,
  but whether a movie loops must be checked again on a corrected simulator.
* 2026-12-24: added an example under ALWAYS: "every instruction boundary" is meant literally.

Reader: the checker in this folder (`GBLean/Movie.lean`). Any simulator may write it.
All multi-byte integers are little-endian. File length must be exactly
`32 + 36*W + P + L`.

| offset | size | meaning |
|-------:|-----:|---------|
| 0  | 4 | magic `47 42 46 4D` ("GBFM") |
| 4  | 1 | version = 1 |
| 5  | 1 | reserved, 0 |
| 6  | 2 | `W`, number of watch entries (may be 0) |
| 8  | 4 | `P`, number of prefix frames (may be 0) |
| 12 | 4 | `L`, number of loop frames (must be > 0) |
| 16 | 8 | FNV-1a 64-bit hash of the whole 32768-byte ROM file (offset basis 0xcbf29ce484222325, prime 0x100000001b3) |
| 24 | 8 | reserved, 0 |
| 32 | 36*W | watch entries |
| ... | P | prefix joypad bytes, one per frame |
| ... | L | loop joypad bytes, one per frame |

## Joypad byte (1 = pressed)

| bit | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| button | Right | Left | Up | Down | A | B | Select | Start |

Left+Right together, or Up+Down together, is REJECTED (a real d-pad cannot do it).

## Watch entry (36 bytes)

| offset | size | meaning |
|---:|---:|---|
| 0 | 2 | address; must be in WRAM C000-DFFF or HRAM FF80-FFFE |
| 2 | 1 | kind: 0 = ALWAYS, 1 = REACH |
| 3 | 1 | reserved, 0 |
| 4 | 32 | set of byte values: value v is in the set iff bit (v mod 8) of byte (v div 8) is 1 |

* ALWAYS: during the loop, at every instruction boundary, mem[address] is in the set.
  Use this for "not game over" and "not paused".
* REACH: during the loop, at least one instruction boundary has mem[address] in the set.
  It is then visited infinitely often. Use this to show the game is really
  progressing (for example, a line-clear state happens).

"Every instruction boundary" is meant literally, not "every frame". Example from Tetris:
when 9999 lines are on the counter and 4 more are cleared, FF9E passes through 03 for a few
instructions before the game clamps it back to 99, so ALWAYS [FF9E] in {99} is false. (Seen in
movies with SHA-256 0958dbca2e4a... and eb6ed32d41c1...)

Watches constrain the loop only, not the prefix (the title screen is in the prefix).

## Time

* One frame is exactly 17556 M-cycles (70224 clocks), counted from power-on
  hand-off, i.e. cycle 0 is the opcode fetch at PC=0100. Frames are a fixed clock;
  they do NOT follow vblank, and do not restart when the game turns the LCD off/on.
* Joypad byte i (prefix then loop, i from 0) takes effect at the first instruction
  boundary at which the elapsed M-cycle count is >= 17556*i. An instruction that
  straddles the boundary finishes with the old byte. Overshoot is carried, not
  dropped: boundaries never drift.
* An instruction boundary is just before an opcode fetch. An interrupt dispatch
  (5 M-cycles) counts as one instruction. While in HALT, every M-cycle is a boundary.

## Power-on hand-off state (cycle 0)

* A=01 F=B0 B=00 C=13 D=00 E=D8 H=01 L=4D SP=FFFE PC=0100, IME=0.
* Internal 16-bit divider = ABCC (so DIV reads AB).
* LCD on, LCDC=91, STAT enable bits 0, SCX=SCY=LYC=0, BGP=FC, WX=WY=0;
  PPU is in line 153 at dot 396 of 456 (LY reads 0, STAT reads 85). Line 0 starts
  60 clocks later.
* IF=E1 (vblank request pending), IE=00, TIMA=TMA=0, TAC=F8, SB=00, SC=7E.
* WRAM, HRAM, OAM all zero. (Real hardware: unspecified. The checker can also be run
  with other fills to test that the result does not depend on it.)
* VRAM as the boot ROM leaves it: zero, except the logo tiles decompressed from ROM
  header 0104-0133 (each nibble doubled horizontally and vertically into the low bit
  plane, at 8010, 8012, ...), the (R) tile 3C 42 B9 A5 B9 A5 42 3C at 8190, 8192, ...,
  and map bytes 9904-990F = 01..0C, 9910 = 19, 9924-992F = 0D..18.

### Sub-M-cycle phase (clarification added later; nothing above changed)

Number M-cycles from 0 = the opcode fetch at 0100. These are the hardware facts that
fix "off by one M-cycle" questions; any correct simulator should reproduce them.

* A CPU read of DIV in M-cycle n returns the high byte of (ABCC + 4n): the divider is
  incremented just AFTER the CPU's access. (mooneye boot_div-dmgABCmgb: the first read
  returning AC is in M-cycle 13.)
* Interrupts are sampled at the end of the M-cycle, after the access and that increment. So the
  interrupt logic sees any flag (vblank, STAT, timer, serial) one M-cycle earlier than a CPU read
  of IF does. (gbmicrotest hblank_int_scx0_if_b, line_144_oam_int_b, vblank_int_inc_sled; mooneye
  timer/rapid_toggle, serial/boot_sclk_align.) HALT: see SPEC.md section 5.
* A CPU read of LY/STAT in M-cycle n sees the PPU at line-153 dot 396 + 4(n+1), i.e. at
  the end of the M-cycle: M-cycle 14 is the first to see line 0. After a write that turns
  the LCD on in M-cycle w, LY first reads 1 in M-cycle w + 113 (mooneye lcdon_timing-GS).
  tools/boot_timing.py re-derives this position from the boot program's timing;
  the same count reproduces the divider value to within the 8 clocks before the first fetch.

## What the loop must satisfy

Let S be the complete machine state after P frames. Running the L loop frames from S
must give back exactly S: registers, all RAM, OAM, VRAM, IO, the 16-bit divider, the
PPU position, the phase within the frame, and the held joypad byte. The held joypad
byte is part of the state, so the last prefix byte must equal the last loop byte
(or P = 0 and the last loop byte is 00).

Practical consequence for whoever searches for a loop: the divider advances
70224 = 16*4389 clocks per frame and wraps at 65536. If the game never writes DIV,
the loop length L MUST be a multiple of 4096 frames.
