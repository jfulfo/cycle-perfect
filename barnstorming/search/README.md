These are the research programs as they were used, not a finished product; the recordings and the proof do not depend on them.

# Barnstorming: the searches before the proof

They need Linux, `gcc`, `g++`, Python 3 and your own dump of the cartridge, SHA-1 as in [../README.md](../README.md). No graphics card. The emulator and the fast model (`cpu.h`, `emu.h`, `model.h`, `movie.h`, `replay.c`) are already in [../tools/tables](../tools/tables). One program: `g++ -O3 -march=native -w -I../tools/tables -o approach approach.cpp`, the C programs with `gcc` in the same way, those for Stella with `-ldl` at the end.

`sh verify_all.sh ROM RECORD.input STELLA.so` builds everything and runs the whole chain in the order below, with the exact arguments of each step. Give full paths. It uses about four threads and less than 3 GB and took more than 20 minutes on our PC. `RECORD.input` is the input log of the earlier published run by another player and `STELLA.so` the libretro core of Stella, built from its source; neither is here.

| program | what it does |
|---|---|
| `cputest.c` | the processor against SingleStepTests (not included) |
| `modeltest.c` | makes the contact tables from your ROM and compares the fast model with the emulator in random play |
| `poke3.c`, `poke4.c` | the contact tables against Stella: the same state is put into both. `poke3` windmill and barn, `poke4` geese and random play |
| `approach.cpp` | search, stage 1: every way from the start to the first counted barn |
| `first_any.cpp`, `check164.cpp` | the same question with looser rules, and by a second program written separately |
| `chain.cpp` | search, stage 2: the nine knocks back, from every end of stage 1 |
| `bounds.cpp`, `tail.cpp`, `coast.c` | bounds without the height; what can still be counted when the input has ended |
| `sampletest.c` | states taken from the searches, one step in the emulator |
| `build.c`, `mkbk2.py` | join the two stages, choose the switch presses that avoid the geese, and write the recording, also for BizHawk |
| `stella_check.c` | plays a recording in Stella and compares 28 bytes of RAM in every frame |
| `edges.c`, `edges.sh` | short games past the edges of barn and windmill, played in Stella. `sh edges.sh STELLA.so ROM TRIES` |
| `audit.c`, `boottest.c`, `colprobe.c` | what a recording does by the rules of the game; which power-on values matter; which contacts the picture shows |
| `chipscheck.sh` | the long test of the assumption `Chips` (about an hour); a short form is in `../checks/tests.sh` |
| `mame/barall.sh`, `mame/bar.lua` | the recordings in MAME 0.289, buttons only, and six controls with one changed input. `MAME=program sh mame/barall.sh ROM OUTDIR` |

## State

The searches are **SEARCHED**: every choice in our model, whose agreement with the game is tested. The bound itself is proved, see [../README.md](../README.md). All programs were compiled. In MAME both recordings finished in frames 912 and 913, and none of the six controls finished. For the other steps we have the results of the first runs only; they are in the table in [../README.md](../README.md#tests).

**Missing:** the published run by another player; Stella; a script that changes a copy of Stella to set its power-on timer, because it contains lines of Stella's source.
