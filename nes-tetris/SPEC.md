# The machine, in words

This is the author's text from the source project. Programs that it names and that are not in this folder (`facts.cpp`, `merge.cpp`, `align.cpp`, `power2.cpp`, the script for Mesen) are in that project.
In this folder the name `Tetris` stands for the source project's `TetrisRule1`. The theorem for rule 0 is not in this folder.

What the theorem talks about: an NTSC NES (processor RP2A03G, picture unit 2C02G) with the unmodified Tetris cartridge (MMC1 board,
32 KB program, SHA-1 of the program bytes checked in Lean), one standard controller in port 1, nothing in port 2 or
the expansion port. The model has the parts that this program can notice. Whatever else a program could touch
stops the check (list at `Fault` in NesLean/Machine.lean).

## What the theorem claims

There is an endless list of button bytes, one per picture, such that the console, started from the stated power-on
state, (1) never does anything outside the model, (2) from some moment on is always "in play", (3) completes
rows again and again, and (4) reaches every picture. The run starts at power-on, not at a saved state. The saved states only cut the
run into pieces, and a wrong one makes the check fail.

| theorem | branch rule | starts |
|---|---|---|
| `nes_tetris_forever_from_every_start` (StatementAll.lean) | 1: a taken branch inside a page delays the interrupt by one instruction | **every** picture position (89,342 dots), both parities, both values of the blank flag, every content of the 2,048 bytes of RAM except one pattern, the mark of a warm start (12 34 56 78 9A in $750 to $754). **The buttons depend on the start.** Whole dots only; registers, video memory, palette, sprites and cartridge registers have the fixed values of "Power-on". Status: PROVED (trusts compiler), rebuild by a second agent pending |
| `nes_tetris_forever` (Statement.lean) | 1 | one: Lean position 0, parity 0, flag down, RAM all 00. This is where the emulator NesHawk starts |
| `NES.Tetris.forever` of the source project | 0: assumes that a taken branch does not delay the NMI, as Mesen does; nesdev describes the opposite | one: `align` = 1, parity 0, flag down, RAM all 00 |

Which rule is right: a switch-level simulation of the 6502's transistors (visual6502) shows the delay for NMI and IRQ alike, also in the game's own wait loop. That is a simulation of the
6502, not of the console's own chip, and not a measurement.

Taken from watching the game, not proved: $C0 = 4 means a game in play; $68 = 10 is the closing curtain;
$56 is the number of rows just completed.

Nothing is claimed about picture or sound. Sound registers are not part of the state.

**The theorems and the movies.** The theorems say only that such buttons exist. They do not name them, and they do not say that a state comes back.
Their proofs do use particular buttons: those packed in the data files, played from power-on and then repeated from a state that has come
back. That these are the released movies (`movie_rule1.bin`, SHA-256 `0279d039ac9f40cb9431b8b517ddb7bc21d1170730dbe6c43fff3f6cffdf5be3`, and `movie.bin`, SHA-256
`9943d006f0920056dd16b0222a55686b2eb886af56dc59e7b05f6d5735e26ffd`; both 55,416,668 pictures, loop from picture 1,677,148 to the end) is not a theorem. `tools/unpack.py` unpacks
the files and compares every picture: SAME for both. That the program is the cartridge is a second theorem, `rom_sha1`, about the same constant `rom`.

**Limits of the claim.**

- **The branch rule** is part of each claim (table above).
- **The mark of a warm start** is left out (see below).
- **Fixed at power-on:** registers, video memory, palette, sprites and the cartridge's registers; see "Power-on".
- **Our model of the console**, not a console. Five of its timing details were taken from Mesen. No real console was used.
- **The meaning of $C0, $68 and $56** was found by watching the game. It is not proved.
- **The Lean compiler is trusted.** Each part of the check (39 for `forever`, 82 for `forever_all`) is run by compiled code (`native_decide`), which adds one axiom per part.
- **No independent emulator has played a full movie without help.** The check of the main movie in NesHawk was made in segments and stopped before the end; see README.md.

## Hardware facts the result rests on

"Matters" = what happens over 320,000 frames (levels 18 to 255, the wrap to 0 and on to level 11) if the fact is replaced by a wrong version (nes-tetris, `tools/facts.cpp`).
The game position is the board, pieces, lines, level and random number at each frame. All rows are also covered by the comparison with Mesen 2.1.1 below.

| fact | source | how often used in 320,000 frames | wrong version noticed? |
|---|---|---|---|
| Time and bus accesses of each documented instruction | SingleStepTests nes6502, 1,500,000 tests, 0 mismatches | always | control with a wrong bus: all tests fail |
| 3 dots per cycle; 341 x 262 dots; blank flag up at line 241 dot 1, down at line 261 dot 1 | nesdev, PPU frame timing, NMI | every frame | |
| Every second picture is one dot shorter while the picture is on | nesdev, PPU frame timing | 159,992 | yes: 319,985 of 319,995 interrupts move. Game position: unchanged |
| Sprite copy: 513 cycles, or 514 depending on the parity of the cycle | nesdev, DMA | 319,995 copies, 162,695 of them long | yes: 267,293 interrupts move. Game position: unchanged |
| NMI is looked at before the last cycle of an instruction; it takes 7 cycles | nesdev, CPU interrupts | 319,995 | one cycle later: 277,090 interrupts move. Game position: unchanged |
| After a taken branch inside a page the NMI is seen one instruction later | transistor-level simulation of the 6502 and nesdev: yes; Mesen 2.1.1 does it for IRQ only; NesHawk does it for NMI too | about every second picture | `rule` chooses; a movie closes under each |
| Reading $2002 gives and clears the flag; a read in the wrong dot loses the flag and the NMI | nesdev, NMI, PPU frame timing | 8,381 reads, 10 with the flag up, 0 at the critical dot. The same numbers hold for all 55,416,668 pictures of the main movie: every read is in the first 2,000 | not clearing it: wrong game from frame 756. The critical dot is never used |
| Bits 0-6 of $2002 | not modelled: using them is a fault | never used | |
| Turning NMI on while the flag is up raises one at once | nesdev, NMI | never used | |
| MMC1: five writes, low bit first; the second of two writes in a row is ignored | nesdev, MMC1 | ignored 3 times | taking it changes nothing |
| Controller: strobe, then A B Select Start Up Down Left Right, then ones; the byte read is $40 or $41 | nesdev, Standard controller | every frame | |
| Frame interrupt off after $C0 is written to $4017; the I flag is never clear (else a fault) | nesdev, APU Frame Counter | | |
| Sound samples (DMC) steal cycles | nesdev, DMA | never used; starting one is a fault | |
| Sprite copy while the picture is drawn garbles sprites | nesdev, PPU registers | once | a program cannot see it (reading $2004 is a fault) |

The sprite address ($2003) is 0 at every copy and the copy always comes from page 2.

## Power-on

Checked by comparing the complete state over 320,000 frames with a reference start (`tools/merge.cpp`), and the game position (`tools/align.cpp`, `tools/power2.cpp`).

| at power-on | real console | here |
|---|---|---|
| A, X, Y = 0, S = $FD, I set; reset takes 8 cycles to the first instruction | nesdev agrees on the registers; the 8 is Mesen's count | fixed |
| RAM contents | unknown | `forever`: one stated fill, 00. `forever_all`: every content that does not hold the mark of a warm start, see below |
| Video memory, palette, sprites | unknown | 0 in the theorem. Tested with random contents: same complete state from frame 3 on, except 1,026 bytes of video memory and palette that stay as they were. The processor cannot see them, because a read of video memory is a fault |
| MMC1 control and bank registers | unknown apart from the program bank | control $0C, others 0; the program resets it before use |
| Picture position relative to the CPU clock | any | `forever`: one position. `forever_all`: every dot; a real console has finer steps, a quarter of a dot, that no program can see except at the edge of a dot |
| Parity of the sprite-copy cycles | either | parameter `par`; `forever_all`: both |
| Blank flag | either | parameter `vbl`; `forever_all`: both |
| Writes to $2000, $2001, $2005, $2006 lost in the first 29,658 cycles or so | yes | not modelled. The game makes 2 such writes; losing them does not change the game position in 320,000 frames |
| Odd/even picture | starts even | fixed |

## Every start (`forever_all`, NesLean/Starts.lean)

There are 89,342 dots x 2 parities x 2 flag values = 357,368 starts, and for each every RAM content without the mark. One movie does not close from all of them. But they fall
together quickly, and a walk through the menus can bring each of them into step:

- **A.** One picture without buttons leads from each start to one of **350** states, whatever the RAM holds. 552 starts use the RAM earlier; they are followed case by case.
- **B.** The game compares the five bytes $750 to $754 with the mark and stops at the first difference: 5 places x 255 values = 1,275 cases. From each of the 350 states and for each case, 10 pictures lead to one of
  **90** states.
- **C.** For each of the 90 there is a walk: some minutes of menu screens that end in the movie's own complete state at its picture 400. These walks were found by search; Lean only checks them.
- **D.** From there the movie goes on. Its 39 parts are run once more with $755 to $7FF marked as unknown.

So the buttons depend on the start, and somebody at a real console would have to know the start in order to choose them. That is about closing the loop. For
passing level 255 once the start seems not to matter: 320 of 320 runs from random starts kept the main movie's game position through them (tested, in 247 different start positions).

How unknown RAM is treated: a second machine (NesLean/Track.lean) carries a mark for each RAM byte whose content is
not known, and stops as soon as such a byte is used. NesLean/Transfer.lean proves that whatever it does without stopping, every
console that it stands for does too. The game never uses the 171 bytes $755 to $7FF, so they are at the end of the loop what they were at its start.

**Controls:** a walk with one run of buttons a picture longer, or the walk of another start, is refused, and its neighbour is still accepted; without the needed half of the second table B is refused; with neither table A is refused.

**The one exception.** What the mark is: the game writes it into these bytes after it has cleared the high scores. When it starts and finds the mark, it takes this for a
"warm start" (the reset button was pressed, the RAM was not lost) and keeps the high scores. After a real power-on the five bytes can hold the mark only by chance.

**With the mark in place** nothing is proved. Tested with the rule 0 movie and three kinds of remaining RAM (00, FF, one random fill), 300,000 pictures each: play begins at the same picture,
board and pieces are never different, no game over; but the kept high scores differ to the end, so the complete state is not the same.

## Comparison with emulators by others

**Rule 0, Mesen 2.1.1.** `tests/Trace.lean` runs the definition itself (not the fast runner) and writes for each NMI: CPU cycle, interrupted address,
stack pointer, and a hash of all RAM. A script writes the same from Mesen 2.1.1, playing the same movie without help from power-on.

**Result, 320,000 frames: 319,995 interrupts, 0 differences** in cycle number, address, stack pointer and RAM. The movie goes from level 18 to 255,
through the wrap to 0 and on to level 11. Nothing was fitted: the model starts at cycle 8, as Mesen does. Controls: with the other branch rule 161,167 interrupts have different RAM; with
the picture moved by one dot the first difference is at interrupt 13.

Limit: five timing details were set to match Mesen before the model was written. For these Mesen is the source, not a witness:

1. the length of the reset sequence: the first instruction starts after 8 cycles;
2. the picture position at that moment (`align` = 1);
3. the race at $2002: what a read gives in the dots next to the start of the blank;
4. when an interrupt that has just been raised can still be cancelled;
5. which cycles are even, for the 513 or 514 cycles of the sprite copy (`par` = 0).

**Rule 1, NesHawk (BizHawk 2.11.1).** NesHawk has the delay of its own accord and starts where `Statement.lean` starts. 19,990 pictures from power-on without help: 19,986 interrupts, 0 with a different address or
stack pointer. This compares NesHawk with our C++ emulator. The movie of the theorem, from NesHawk's own power-on without help, gave equal RAM at 310 of 310 moments in 310,000 pictures. A replay of the whole movie there, in 925 pieces, was stopped: 221 joined, 3 refused, 701 not run (README.md).

**The small emulator `tools/clocked` of ratnes** (commit 1975c9a7; its authors compare it with their model and call it untrusted; mapper byte set to 0 by us, which changes nothing for the processor: in all 55,416,668 pictures the program stays mapped straight through) played the first 312,000 pictures of this movie from six start phases, each from level 18 to 255, through the wrap to 0 and on to level 5.
In two phases the RAM was equal at 312 of 312 moments, in two it was different at one moment, and in the last two at 14 and 15 moments, those from picture 300,000 to the end of the run among them. Where we looked, at most 4 bytes of the stack ($1EC to $1F1) were different and nothing else.
The whole movie, from two phases at one place in the picture, plays to the end there: 2,142 of 2,144 bytes of its state are the same where the loop begins and ends, and the RAM is equal to ours at 55,370 of 55,416 moments. At the other 46 its RAM is our own RAM 5 to 113 processor cycles later in the same picture: the two programs look at slightly different moments while the game is still working.

No real console was used.

## Related work

Beneficial-AI-Foundation/nes-lean is another open NES project in Lean. No code was taken from it.
The replay theorem (NesLean/Replay.lean), SHA-1 and the reading of files come from the sister project gb-lean.
