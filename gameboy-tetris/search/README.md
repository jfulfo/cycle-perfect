These are the research programs as they were used, not a finished product; the movie and the proofs do not depend on them.

# Game Boy Tetris: search and tests

They need Linux, `gcc`, `g++` (C++20), `make`, `patch`, Python 3 and your own dump of the cartridge, SHA-1 as in [../README.md](../README.md). No graphics card. Run everything in this folder. Our Game Boy core (`gb.c`, `gb.h`, `gbx.c`, `starts.h`) is already in [../tools/routes](../tools/routes) and is taken from there.

```sh
make                                  # programs into build/
make as-used                          # play and lap with the core with which the movie was made
```

## The search, in order

| program | what it does |
|---|---|
| `loop/logic.h`, `loop/plan.h`, `loop/tet.h` | a fast model of the game's rules, the beam search over landings on it, and the link to the emulator core. The shapes of the pieces are read from your ROM |
| `loop/probe.cpp` | first measurements: when the game reads the buttons and the random numbers. `build/probe ROM` |
| `loop/play.cpp` | the lead-in: from power-on to level 20 with an empty field |
| `loop/lap.cpp` | looks for one lap of 4,096 pictures that comes back to the same field and pieces, repeats it until the whole machine state comes back, and writes the movie |
| `loop/core-as-used.patch` | the core was corrected (timing of interrupts) after the movie had been made. With today's core the search takes another way; this patch gives the earlier core back |
| `starts.c` | for the theorem about other starts: all starts of the model up to the state after the first screen, and random starts played to the movie's state with the routes. The search for the routes itself is `../tools/routes/graph.c` |

The movie again, with the core of that hour:

```sh
build/as-used/play ROM .tmp/warm.bin
build/as-used/lap ROM .tmp/warm.bin 8 .tmp/lap.bin .tmp/new.gbfm 6000 1
cmp .tmp/new.gbfm ../movies/tetris-loop.gbfm
```

The routes: `../tools/routes/make.sh` writes the plan to `../build/routes/graph.txt`; then `build/starts all ROM MOVIE` and `build/starts replay ROM MOVIE PLAN 2000 1`.

## The tests

| program | what it does |
|---|---|
| `loop/verify.c` | plays a movie and compares the whole machine state after each lap; knows nothing about Tetris. `build/verify ROM MOVIE 3 r` |
| `tests/sensitivity.sh` | the same from 18 power-on states |
| `tests/sm83.c`, `tests/sm83.py` | the core against SingleStepTests/sm83 (not included). `python3 tests/sm83.py FOLDER` |
| `tests/mooneye.c` | runs assembled mooneye tests (not included). `build/mooneye FILES` |
| `sameboy/build.sh` | builds the comparisons below with SameBoy v1.0.5: `SB=folder-of-its-source sh sameboy/build.sh`. You need its source and its own DMG boot ROM (`BOOT`); neither is here |
| `sameboy/mkboot.py`, `fitboot.py`, `bootlen.c` | make from SameBoy's boot ROM one that hands over at the documented moment (`TIMED`). `python3 sameboy/fitboot.py ROM BOOT TIMED` |
| `sameboy/xc.c` | plays a movie in SameBoy, on request in step with our core. The 153 laps: `build/sb/xc ROM MOVIE TIMED seed=2 lock=0 render=0 laps=3 period=150` |
| `sameboy/cmp.c` | both emulators on their own; shows the first random number that differs |
| `sameboy/samecmp.c` | the moment of each interrupt in SameBoy and in our core. `build/sb/samecmp ROM TIMED` |
| `sameboy/sbany.c`, `sameboy-samples.sh` | SameBoy as shipped with wait, resets and movie; 200 random starts |

## State

Status of these programs: tools, not proofs. All were compiled. The movie was made again with the two `as-used` commands and was the same, byte for byte. Earlier results of the tests are in the table in [../README.md](../README.md#tests). `play` took about two minutes on our PC.

**Missing:** a test of interrupt timing whose small programs follow the published tests of gambatte and wilbertpol line by line; test files of others; the ROM and everything made from it.
