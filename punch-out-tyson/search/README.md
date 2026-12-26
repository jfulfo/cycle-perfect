# The fight against Tyson: further programs

These are the research programs as they were used, not a finished product; the search does not depend on them. What is needed to [repeat it](../README.md#repeat-it) is in `../tools`, the short second check in `../check`. Here are the tests, the attempts to refute the result, and the search on a graphics card, as described in [mistakes and checks](../MISTAKES_AND_CHECKS.md). The status stays **SEARCHED, not proved**.

You need: Linux, g++, Python 3 with NumPy, and the game at `roms/punchout.nes` in the top folder of this repository. Start everything in the folder `punch-out-tyson`. The buttons to the bell and the fast core come first, as in `tools/repeat.sh`:

    mkdir -p build local
    python3 tools/mkpw.py local/in1.bin 680 250
    g++ -O2 -w -DGENRX -o build/genrx tools/genrx.cpp && build/genrx local/in1.bin build/fastrx.inc 200000 1

`build/` and `local/` then hold parts of the game. Do not pass them on. The first lines of each program say how to start it. "MOVIE" is always the published fight by McHazard, which is not included; `../punch-out/search/tools/bk2in.py` makes a button file from the `.bk2`.

## Tests of the model and of the start

Build: `g++ -O2 -march=native -w -pthread -DFASTRX -I build -o build/NAME search/NAME.cpp`

| program | question |
|---|---|
| `simcheck` | does the fight program alone (`src/sim.hpp`) do the same as the full emulator? |
| `rxtest` | does the fast version made from the ROM do the same as the plain one? |
| `clockcheck` | does our count of clock frames agree with the game's clock? |
| `tasline`, `inset3.py` | is the published fight inside the finished search, hit by hit? |
| `bellstart` | do buttons or luck matter right after the bell? |
| `startfree`, `livekey` | which places of memory are read before they are written, so that old values could matter? |
| `prefight`, `allbells`, `leftover` | what can the time before the bell leave behind? |
| `lockstep` | does such a left-over value ever change anything? |
| `mkpoke.py` | makes the other start of the first run, for `POKE=file` in `tools/repeat.sh`; reads the output of `startfree` and `livekey` from `local/live1.txt` and `local/lw.txt` |

## `refute/`: the agent that tried to refute the search

Build: `g++ -O2 -march=native -w -pthread -o build/NAME search/refute/NAME.cpp`

- `simrel2`: real fights in the full emulator; is every step one that the model allows?
- `cntrel`: the same for the counts after a fall.
- `latefall`, `realhits`: falls and hits after long waits. `cmpset` looks the states up in the finished set.
- `listcheck`: the lists of next hits made again with exact states instead of check numbers.
- `fightcheck.py`: the last step again by other code: `python3 -I search/refute/fightcheck.py local/run 2382 local/runall`.

## `second/`: fights and controls of the second program

They use the emulator and model in `../check`. Build: `g++ -O3 -march=native -w -std=c++20 -pthread -I check -o build/NAME search/second/NAME.cpp check/em.cpp`

- **Fights for `check/look.cpp`:** `pub` (the published one), `mk` (changed copies of it, simple players, wide searches). `pub`, `mk` and `beam` read the published run as `local/movie.txt`, the file `Input Log.txt` of its `.bk2`.
- `beam`: looks for a faster fight in the real game with luck as wished.
- `rules`, `norm`, `chk`, `mh`, `misc`, `census`: tests of the rules in `../rules/TABLE.md` and `../rules/ASSUMPTIONS.md`.
- `slt`, `tfast`, `st`: its fast versions against its full emulator, and statistics of the fights.

## `card/`: the search on a graphics card

It dropped many situations on the way (`BEHIND`), so what it shows is evidence and no full search. It was used on one NVIDIA RTX 4070 Ti SUPER under Windows with WSL; the paths of the driver in `src/gpu.hpp` are those of WSL. The program of the card is compiled when it starts, with NVIDIA's library NVRTC (not included): `NVRTC` is the folder with its `include` and `lib`. A lock and pauses (`src/turn.hpp`) let other programs use the card; above 83 degrees the programs stop.

Start in `search/card`, after `sh build.sh` in [the whole-game folder](../../punch-out/search), whose emulator and model it uses:

    export ROM=$PWD/../../../roms/punchout.nes NVRTC=/path/to/nvrtc; mkdir -p build local/x
    g++ -O2 -march=native -w -DFASTRX -I ../../../punch-out/search/build -I $NVRTC/include -o build/NAME tools/NAME.cpp -ldl      # control: without -DFASTRX

| program | what it does |
|---|---|
| `randtest`, `control` | the processor in `src/core.h` against the plain one, on random steps and with changed programs |
| `tybtn`, `tyclock` | do 21 button settings stand for all; when does the fight read the clock |
| `tkey` | measures which places of memory a state needs (`local/x/key`) |
| `tycong`, `learn.sh` | learns which of them may be forgotten in which situation |
| `tyctst` | tests key and rule through falls and counts |
| `tyfull`, `tychain.sh` | the search, one leg after the other; `tystart.py` and `tyex.py` make the starts of the next leg |
| `typub`, `typubrun.sh` | control: each leg from the published fight |

They need `local/tybell.rec`, one record of 2,050 bytes: picture 59,978 of the published run in the file that `snap` of the whole-game folder writes. `learn.sh` wants more such pictures.

## What was tried here

All C++ programs were compiled, and all scripts passed a syntax check. `misc` was started for a second. Nothing else was run again from this folder, and nothing on the graphics card.

## What is missing

- **Earlier versions** of the search and of these tests (`clos.cpp`, `fight2.py`, `merge.py`, `supertest.cpp`, `simrel.cpp`), which comments still name.
- **The scripts that only started long runs** on our PC.
- **The comparison of the card's processor with the Tyson model.** It needs an older version of the model.
- **Anything from the game**: ROM, memory, scripts of the fighters, tables, and the reading notes about them.
