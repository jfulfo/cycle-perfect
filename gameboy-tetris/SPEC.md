# What the model says a Game Boy is

For a reader who does not want to take our word for it. Everything here is a definition in
`GBLean/CPU.lean` and `GBLean/Machine.lean`; this file says it in English, says where each
fact comes from, and says what is left out.

**Policy.** Where the model does not know the answer it does not guess: it sets the field
`fault`, and the checker rejects any run in which `fault` is ever non-zero.

## 1. The claim

Let `u : Nat → UInt8` give one byte of held buttons per frame, for ever. Then
`play rom fill u n` is the complete machine state after `n` steps from power-on. One step is
one instruction, one interrupt dispatch, one M-cycle of HALT, or the taking of a joypad byte.

`GB.tetris_forever` (GBLean/Tetris.lean): if `checkTetris rom fill mv = true` for some movie
`mv`, there is a `u` such that

1. `fault` is 0 at every step, for ever;
2. from some step on, at every step, byte FFE1 is 0 and byte FFAB is 0;
3. byte FF9C is 6 at infinitely many steps;
4. any number of frames is eventually reached (the machine does not get stuck).

What the bytes mean is *not* proved; it is an observation about the game:

* FFE1 is the game's state number. In 440,000 frames of random play it went to 0 when play
  began, and topping out took it 00 → 01 → 0D → 04, the game over screens.
* FFAB is 1 while paused, 0 otherwise.
* FF9C counts 1..6 while completed rows flash, and is 0 at other times. So (3) says that rows
  are completed for ever: this is real play, not an idle screen.

You need not trust those readings alone: the movie can be watched.

## 2. Which ROM

`rom` is a variable in the theorem. The hypothesis `checkTetris rom fill mv = true` contains
`sha1 rom = "74591cc9501af93873f9a5d3eb12da12c0723bbc"` (Tetris, 32 KB, version byte 1, no
mapper). A hash names a file only as far as nobody has found a second file with that SHA-1;
SHA-1 is no longer collision-resistant, but the ROM predates that. The bytes themselves are
not in this repository. Two ways to tie the theorem to the real bytes:

* `gbcheck tetris ROM MOVIE` reads the file and evaluates `checkTetris` on its bytes.
* `lake build Closed.Tetris` puts the bytes of the user's own file into the theorem
  (`GB.TetrisClosed.forever`), leaving no hypothesis.

## 3. Time and input

* The unit of time is the M-cycle, 4 clocks of 4.194304 MHz.
* A frame is exactly 17556 M-cycles (one LCD refresh), counted from the first opcode fetch at
  0100. It is a fixed clock, not tied to vblank.
* The joypad byte for frame i takes effect at the first instruction boundary at or after
  M-cycle 17556·i. Between those moments the buttons do not change. (A real player is not
  bound to this grid; restricting the player only makes the claim stronger.)
* Left+Right or Up+Down together is a fault: a real d-pad cannot do it.
* A press seen on a selected row requests the joypad interrupt. No contact bounce.

## 4. Power-on state

The boot ROM is not run. The state is the one it leaves on a DMG with CPU A, B or C:

| what | value | source |
|---|---|---|
| A F B C D E H L SP PC | 01 B0 00 13 00 D8 01 4D FFFE 0100 | mooneye `boot_regs-dmgABC` |
| divider | a DIV read in M-cycle n returns the high byte of ABCC + 4n | mooneye `boot_div-dmgABCmgb` |
| IO registers | as `Machine.powerOn` | mooneye `boot_hwio-dmgABCmgb` |
| PPU | the first M-cycle sees line 153, dot 400 | gbmicrotest `poweron_*`, see below |
| VRAM | logo tiles, ® tile and their map | known boot ROM behaviour |
| work RAM, high RAM, OAM | **unknown** | random on a real console |

F = B0 assumes a non-zero header checksum byte, which is the case here.

*Divider and PPU position.* Published tests fix both to the M-cycle:

| what | source | allows our value shifted by | kind of evidence |
|---|---|---|---|
| divider | mooneye `boot_div-dmgABCmgb` | 0 only | measured on DMG A, B, C (its header) |
| PPU | mooneye `boot_hwio-dmgABCmgb` | -34 to +16 M-cycles | measured on the same units |
| PPU | Gambatte `display_startstate/stat_1_dmg08`, `stat_2_dmg08` | 0 only | labelled DMG-CPU-08; no log says who ran it on what |
| PPU | gbmicrotest, 47 `poweron_ly/stat/div/oam/vram` tests | 0 only (tried -3 to +3) | README: checked on real hardware, "version DMG-CPU-08 I believe" |
| both | `tools/boot_timing.py` | - | counted from the boot program, not measured |

So the exact PPU position rests on two test sets whose authors' own records of the hardware are thin,
and on a count that agrees with them. The rows for Gambatte and `boot_hwio` are taken from the
emulator cross-check (see README.md). `micro shift N` repeats the gbmicrotest row.
The count is 5,860,081 M-cycles; it gives the divider to within the 8 clocks between reset and the
first fetch. Positions finer than one M-cycle are not covered by the power-on tests.

*RAM.* Every byte is marked "never written". Reading one before writing it is a fault, so an
accepted run does not depend on the initial contents. (That the marking does what it says is
by inspection of `needDef`/`define`; it is not a Lean theorem.)

*Which consoles.* This state, and the simple theorem about it (`StatementSimple.lean`), is about DMG-CPU revisions A, B and C, which share a boot ROM. The first
units (DMG-CPU without a letter, "DMG-0") have another one and start elsewhere (DIV 18, STAT 81, LY
91 according to Pan Docs), so **the movie alone should not work there**. The main theorem covers them and the Pocket, see 4a. Super Game Boy and Color are covered by neither. Differences between single units and a dirty cartridge contact are not modelled.

### 4a. The start-up set of `GB.AnyTetris.forever`

`Start` (GBLean/Start.lean) replaces the single state above by a set. `x.machine rom c` is the console at the hand-off.

* `x.model`: the registers of DMG-0, of DMG-CPU A/B/C or of the Pocket (mooneye `boot_regs-dmg0`, `-dmgABC`, `-mgb`).
* `x.div`: any 16-bit divider. The model moves it by 4 per M-cycle and nothing looks at bits 0 and 1 (proved: `Sys.lowSim`).
* `x.pos`: how many M-cycles the picture is ahead of the state above, 0 to 17,555. It is defined by letting the hardware run
  alone for that many M-cycles (`Sys.ticks`), so every state is one that the PPU model really passes through. IF is then set back to E1.
* `x.vram`, `x.wram`, `x.hram`, `x.oam`: any contents of the right size.
* All other registers have the documented values of the table above.
* `c`: the player's clock. The first joypad byte is taken at the hand-off, the second after 17,556 - c M-cycles, then one every 17,556.

Here the independence from the RAM contents IS a theorem (`Tr.trackSim`): a run of the tracked machine in which nothing was noted is
the run of every console that differs only in unwritten bytes and in the divider. The warning about `needDef` in section 4
applies to the older theorem only.

Divider and picture are independent in this set. A boot ROM ties them together, so most members of the set are not known to occur.

## 5. CPU

All defined opcodes except STOP, with the order and M-cycle of every bus access. Checked against
SingleStepTests/sm83, every access included. STOP and the 11 undefined opcodes are faults.
EI acts after the next instruction. HALT with IME=0 and a pending interrupt triggers the halt
bug. Interrupt dispatch takes 5 M-cycles; IE is sampled after the high byte of PC is pushed.

**When an interrupt is taken.** At the end of an instruction the CPU acts on the IF bits that a
read of IF would return in the *next* M-cycle (`Sys.iflag`; the theorem `Sys.iflag_eq` says exactly
this). A read latches IF early in its M-cycle, the decision comes at the end, and a flag can rise in
between: then an instruction reads 0 from IF and the interrupt is taken straight after it. The rule
is the same for every source. HALT wakes on a sample about two clocks earlier (`Sys.hflag`), so
flags that rise in those last two clocks wake it one M-cycle later than they would interrupt running
code: the timer, mode 2 on lines 1-144, and mode 0 when its position in the M-cycle is 1 or 2.

| source | running code | HALT |
|---|---|---|
| vblank | `vblank2_int_*`, `int_vblank1_*`, `lcdon_nops_to_vblank_int_*` | `vblank2_int_halt_*`, `lcdon_halt_to_vblank_int_*` |
| STAT mode 1 | `vblank_int_inc_sled`, `vblank_int_nops_*` | `vblank_int_halt_*` |
| STAT mode 2 | `oam_int_*`, `int_oam_*`, `line_144_oam_int_*`, `lcdon_to_oam_int_*` | `oam_int_halt_*`, `int_oam_halt`, mooneye `intr_2_*` |
| STAT mode 0 | `hblank_int_*`, `int_hblank_*` at SCX 0-7 | `int_hblank_halt_scx0-7`, mooneye `hblank_ly_scx_timing-GS` |
| STAT LYC | `lyc1_int_*`, `int_lyc_*`, `line_153_lyc0_int_inc_sled` | `lyc*_int_halt_*`, `int_lyc_halt` |
| timer | `int_timer_*`, mooneye `rapid_toggle` | `int_timer_halt*` |
| serial | mooneye `boot_sclk_align` | no test; treated like the timer |
| joypad | **no published timing test found** | none |

Names without a remark are from gbmicrotest. A press in a movie arrives at an instruction boundary by
definition (section 3) and can be acted on at once.

*Correction, 2026-12-24.* The first version of the model applied this rule only to the timer and the serial
port. It took vblank and STAT interrupts one M-cycle late. A reviewer found it with
gbmicrotest; the cross-check project found it independently with Wilbert Pol's `vblank_if_timing` and
Gambatte's `lycint_vblankirq_1`. The corrected machine passes their rebuilt versions of those tests
(12 of 12), which were not used in making the correction.

## 6. Memory map

| range | model |
|---|---|
| 0000-7FFF | ROM; writes do nothing (no mapper) |
| 8000-9FFF | VRAM; reads give FF and writes are lost while the PPU owns it |
| A000-BFFF | nothing there: reads are a **fault**, writes do nothing |
| C000-DFFF, echo E000-FDFF | work RAM |
| FE00-FE9F | OAM; closed to the CPU in modes 2 and 3 and during DMA |
| FEA0-FEFF | reads are a **fault**, writes do nothing |
| FF00-FF7F | registers; unmapped ones read FF (mooneye `unused_hwio-GS`) |
| FF10-FF26, FF30-FF3F | audio: writes are dropped, reads are a **fault** |
| FF80-FFFE, FFFF | high RAM, IE |

Within an M-cycle, as a CPU access sees it, the PPU moves first, then the access happens, then the
divider (with timer and serial clock) is incremented. Interrupt flags may still rise after the
access; see "When an interrupt is taken" above.

## 7. Timer, serial, DMA

* TIMA counts falling edges of a divider bit gated by TAC, including the edges made by writing
  DIV or TAC; the reload comes one M-cycle after overflow, with mooneye's rules for writes then.
* Serial: no cable. A transfer on the external clock never finishes. Starting one on the
  internal clock is a **fault** (it is modelled, shifting in ones, but only one test covers it).
* OAM DMA: starts after one M-cycle, 160 bytes in 160 M-cycles, OAM closed meanwhile. A CPU
  access on the bus the DMA is using is a **fault**.

## 8. PPU timing

There are no pixels: they cannot influence the program. Modelled: LY, mode, LY=LYC, the STAT
interrupt line with its blocking, the vblank interrupt, the DMG STAT write bug, the short
first line after switching on, and when VRAM and OAM are open.

Mode 3 lasts 172 clocks + SCX mod 8 + the sprite penalty of Pan Docs' "OBJ penalty algorithm".
On some lines the model does not know the length: the window is on, OAM DMA overlaps a line
with sprites, SCX or the sprite bits of LCDC change mid-line. It then marks the line, and any
CPU access whose result could depend on it (STAT, VRAM or OAM between clocks 256 and 380) is a
**fault**. Tetris does overlap DMA with drawing, and never looks.

Anything that would trigger the DMG OAM corruption bug is a **fault** (checked for a range one
M-cycle wider than mode 2 on each side). Switching the LCD off outside vblank is a **fault**.

On the first line after switching the LCD on, the mode 0 interrupt comes 2 clocks later
(gbmicrotest `int_hblank_*`). Whether the visible end of mode 3 moves too is tested only for SCX mod 8
= 0; where it would matter the length is marked unknown. LY=153 turns into 0 after one M-cycle
(gbmicrotest `line_153_ly_*`). With the window on, gbmicrotest shows mode 3 longer; the model does
not know by how much and says so (fault 6).

## 9. Fault codes

1 undefined opcode or STOP · 2 unmapped read · 3 audio read · 4 DMA bus conflict · 5 OAM bug ·
6 unknown mode 3 length · 8 opposite directions · 9 LCD off outside vblank · 10 internal-clock
serial · 11 interrupt acknowledged in the M-cycle that raises it · 12 read of unwritten RAM

## 10. What is trusted

| step | trusts |
|---|---|
| `replay_loop_forever`, `Clocked.forever`, `check_sound`, `tetris_forever` | the Lean kernel and its three standard axioms |
| "`checkTetris` returned true on this file" from `gbcheck` | also the Lean compiler, its runtime, gcc's back end, the machine |
| `Closed.*` theorems | the same, visible as an extra axiom made by `native_decide` |
| "this is what a Game Boy does" | this document, the test ROMs, and nothing else |
| test ROM binaries | `tools/miniwla.py`, our own assembler for the sources of mooneye and gbmicrotest |
