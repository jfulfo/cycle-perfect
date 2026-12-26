These are the research programs as they were used, not a finished product; the movies and the proofs do not depend on them.

# NES Tetris: search and tests

They need Linux, `g++`, Python 3 and your own dump of the cartridge, as in [../README.md](../README.md). No graphics card. Our emulator is already in [../emulator](../emulator). `./build.sh` builds the programs into `build/`; `./build.sh ROM` also makes a faster emulator core out of your ROM (`build/fast.inc`) and the programs that use it. **`build/` and `.tmp/` then hold parts of the ROM: do not share them.** The first lines of each program say how to start it.

## The search, in order

| program | what it does |
|---|---|
| `src/game.hpp`, `plan.hpp`, `endgame.hpp` | a model of the game picture by picture, the search over landings, and the exact endings: an empty board with given totals. Shapes and speeds are read from your ROM |
| `src/fast.hpp`, `guess.hpp`, `tools/genfast.cpp`, `fasttest.cpp` | the faster core, saved states along the movie, and the comparison of both cores |
| `tools/lines_model.py` | the counters of rows and level, and when they come back together |
| `tools/play1.cpp` | the first player. It also saves the state from which the crash table is made: `build/play1 ROM 18 PIECES STATE` |
| `tools/knobs.cpp` | the crash table: for every value of the row counter, which clears are safe. `build/knobs ROM STATE 0 255 TABLE x` |
| `tools/run.cpp` | the builder. It plays every piece on the emulator, leaves out landings with small margins, steers all counters and closes the loop. `build/run ROM TABLE DIR 32`; it goes on from `DIR/ck.bin` |
| `tools/predict.cpp`, `predict_corrected.cpp`, `turns.cpp`, `inv2.cpp` | which bytes of the state come back, by arithmetic and by trial. The first prediction was wrong in one byte |
| `tools/rewind.cpp`, `super3.sh` | the last 44,000 pieces once more, with a correction: the loop under the interrupt rule of Mesen, which is not published |
| `tools/retarget.cpp`, `r1.sh`, `replay.cpp` | that loop under the other rule, with the last 43,900 pieces searched again: **the published loop** |
| `console/mkshort.py`, `beam.inc`, `top.sh` | the short movie for a console. `mkshort.py` makes its builder out of `run.cpp`. First `SAVEAT=240 SALT=1`, then from the saved state `BEAM=60 BT=100 MIN0=14 MTOP=12` |

A new search need not give the same movie: it depends on seeds and on when it was stopped. Settings are given as environment variables (`SALT` seed, `BRQ` interrupt rule, `PARX` parity).

## The tests

| program | what it does |
|---|---|
| `tools/verify.cpp` | plays a movie and compares the complete state at both ends of the loop. The published loop, unpacked: `build/verify ROM MOVIE 1677148 55416668 -1 0 1 0 0 0` |
| `tools/states.cpp`, `pverify.cpp`, `pverify_test.sh` | the same in pieces side by side, and attempts to deceive it |
| `tools/scan.cpp`, `scan4.cpp` | the margin of every picture; `scan4` over both rules, both parities and all dots |
| `tools/facts.cpp`, `mapper.sh`, `mapper.cpp` | how often each special case of the hardware occurs; whether the cartridge ever changes its mapping |
| `tools/allstarts.cpp`, `phases.cpp`, `merge.cpp`, `align.cpp`, `power2.cpp`, `warm.cpp`, `walkcheck.cpp` | other power-on states. The tables for the theorem about all starts are made by `../tools/make_starts.sh` |
| `tools/device.sh`, `device.cpp`, `device_all.sh`, `console/starts320.sh`, `handover.cpp` | a device at the controller port that counts reads, from random starts |
| `tests/sst2txt.py`, `sst.cpp` | the processor against SingleStepTests (not included): `python3 tests/sst2txt.py FILES \| build/sst` |
| `mesen/` with `tools/nmitrace.cpp`, `pieces.cpp`, `crashpair.cpp`, `shift.cpp` | Mesen 2.1.1 against our emulator: every interrupt (`trace.lua`, `cmp.py`), every piece (`pieces.lua`), the edge of a crash (`margin.lua`). `mesen/mrun.py` starts a script |
| `neshawk/` with `tools/nhcuts.cpp`, `nhregs.cpp`, `nhkeys.cpp`, `nhpc.cpp`, `ramhash.cpp` | BizHawk 2.11.1: `nh.cs` runs its core NesHawk without a window (Windows, `neshawk/build.sh`), `play.lua` runs inside BizHawk |
| `ratnes/ckloop.c`, `ckpts.c` with `tools/moment.cpp` | the movie on `tools/clocked` of ratnes, built with your copy: `gcc -O2 -I CLOCKED ratnes/ckloop.c CLOCKED/clocked.c -o build/ckloop` |

## State

Status of the movies and the proofs: see [../README.md](../README.md), which also has the results of the tests. The C and C++ programs here were compiled. **Not compiled or started for this folder:** `neshawk/nh.cs`, which needs the files of BizHawk, and the Lua scripts. Times and memory of the search were not written down.

Changed for this folder: paths became arguments, and two short tables of the game (speeds, kinds of pieces) are now read from your ROM; they are equal to the ones used before.

**Missing:** the ROM and everything made from it; the emulators and test files of others; the loop under Mesen's rule and the scripts that replayed that one in Mesen in pieces; scripts that only started one step after the other; two scripts that tried to break the builder.
