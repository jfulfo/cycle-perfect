# Tempest: the programs that found the recordings

These are the research programs as they were used, not a finished product; the [recordings](../recordings) and [the test with `play.sh`](../README.md#see-it-yourself) do not depend on them.

**The emulator of our own is in `engine/`.** The code is ours; the behaviour of the hardware in it is written after source files of MAME 0.289, in the mathbox and the vector generator step by step. These files are BSD-3-Clause; [engine/LICENSE-MAME.txt](engine/LICENSE-MAME.txt) names each of them with its copyright holders and must stay with the emulator. It copies MAME's timing and does not prove anything about a real machine. It does not know the undocumented instructions, so it stops where our own program begins; from there MAME is the only witness. The Lua scripts run in stock MAME 0.289.

You need: MAME 0.289, your own ROM set `tempest1`, bash (Git Bash on Windows), Python 3, gcc for the C programs.

## In the order in which they were used

| program | what it does | needs |
|---|---|---|
| `mame.sh` | starts MAME with one of the Lua scripts, without any input device: `MAME=... ROMS=... ./mame.sh SCRIPT.lua` | |
| `arm.lua`, `sync2.lua` | first tests: does the start during the demo keep the trap armed; does MAME save and load a state exactly | MAME |
| `bot.lua` | plays from power-on by the controls, goes back when it loses a life, writes the inputs. It made the game up to level 32 | MAME; settings are environment variables: `START SEED LIM TARGET OUT ...` |
| `variants.py` | which nine spike heights are a usable program, by a small interpreter; writes `variants.txt` | Python |
| `reach.py` | which heights spikers can leave on each level, by calculation | `variants.txt` |
| `goal_sets.txt`, `goal_3244.txt` | the 432 accepted sets of nine heights, and the 24 that the search on levels 32 and 44 aimed at | |
| `wavechg.c`, `wavetab.c` | what changes when the level number changes and a life is lost; level number set by hand in a test copy | emulator |
| `spk2.c`, `pairs.py`, `split.py` | the heights that really appear on each level, and which levels together can make an accepted set. The Python programs read the output of `spk2` from `spkd/LEVEL.txt` | emulator |
| `fire.c` | when a shot appears after a press | emulator |
| `shape.c`, `run_shape.sh` | **the search for the nine spikes.** Plays from the start of level 32 with random policies, goes back when something goes wrong, keeps what is nearer to the nine heights; writes "ready" games (`OUT.r*`) that stand after the lost life | emulator |
| `filter.c` | sorts the ready games: how often do spikes and player last in random play | emulator |
| `dis6502.py`, `asm.py`, `stage.py`, `payload_text.py`, `stream2.py` | a small assembler, our loaders and our program with the text. `ROMZIP=tempest1.zip python3 stream2.py` writes the byte lists `st0.txt` to `st5.txt`; it takes the places of the letters from your ROM set | ROM set |
| `mkstate.lua`, `writer_play.lua`, `write.sh` | **the second search, in MAME.** From a ready game it looks for the shots and turns that write the loader, then brings the rest in. It only reads the memory. `./write.sh FOLDER MOVIE SEED SECONDS`, with `st*.txt` in this folder | MAME |
| `replayp.lua`, `movhash.c`, `timeline.c`, `free.c` | checks of finished games: MAME against our emulator frame by frame, the steps of the game, what else in the memory changes while our program runs | MAME, emulator |
| `replay.c`, `hashall.lua`, `cmp.py` | the test of our emulator: a checksum of work memory and display memory on every frame, from both | MAME, emulator |
| `engine/core.h`, `engine/ops.h`, `engine/load.h` | the emulator: the machine, the instructions of the processor, reading the ROM image and recordings | output of `mkrom.py` |
| `engine/mkrom.py` | makes the emulator's ROM image from your own ROM set. The output holds the game: do not pass it on | ROM set |
| `pclist.c`, `engine/gen.py` | the addresses that recordings execute, and from them a C translation of the game's program, which makes the emulator about three times faster. The output holds the game: do not pass it on | emulator |

Two start files are not here because the recording holds them:

    gzip -dc ../recordings/tempest-1.inputs.gz > all.txt
    head -n 40115 all.txt > w32start.txt      # start of the search for the spikes
    head -n 46121 all.txt > ready.txt         # the ready game from which recording 1 was written

## Compile

    mkdir -p local
    python3 engine/mkrom.py tempest1.zip local          # rom.bin, prom.bin
    gcc -O2 -w -DIDLE -DAVGFAST -Iengine -o movhash movhash.c -lm
    ./movhash all.txt | tail -n 1

All C programs are compiled in this way and look for the ROM image in `local`, or in the folder `ROMDIR`. The searches were run in the faster form, with the translated program; that takes about a minute to compile:

    gcc -O2 -w -DIDLE -DAVGFAST -Iengine -o pclist pclist.c -lm
    ./pclist all.txt > local/pcs.txt
    python3 engine/gen.py local/rom.bin local/pcs.txt local/aot.h
    gcc -O2 -march=native -w -DIDLE -DAVGFAST '-DAOT="aot.h"' -Iengine -Ilocal -o shape shape.c -lm

What the list of addresses does not reach is left to the interpreter, so the result does not depend on it. We made ours from four recordings with a counting copy of the emulator; `pclist.c` is a short form of it.

## What was tried here

All C programs were compiled with the files in `engine/`, all scripts passed a syntax check, and `stream2.py` was started. The steps from the ROM set to `aot.h` were done once: `movhash` played recording 1 up to the start of our own program, with and without the translated program, with the same output. `shape` was started for a few seconds, without the translated program; the searches were not run again.

When the emulator was written it was compared with stock MAME 0.289: a checksum of the whole work memory and display memory on every frame from power-on, in five recordings of 36,000 to 54,000 frames, two of them with random inputs at the end and one with the spikes set by hand on both sides. There was no difference. For this folder only comments and an empty macro for `pclist.c` were added.

## What is missing

- **The seeds of `bot.lua`** for the first 40,000 frames; they were not written down.
- **Earlier versions** of the searches and tests that led nowhere.
- **Anything from the game**: ROM, memory, states, tables made from it.
