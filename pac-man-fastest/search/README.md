# Search programs for the perfect game in 3:08:31

These are the research programs as they were used, not a finished product; the recording does not depend on them.

**Build:** `bash build.sh` in this folder (Linux or WSL; gcc and g++ with C++20 and OpenMP). The programs come into this folder, under the names that the scripts use.
**Needs:** your own ROM set `pacman`; `PMROM=/folder/with/the/files`, and `DIP=CD`. The [emulator](../../tools/search/pacman-emulator/README.md) is shared by all Pac-Man results. No graphics card. Our notes set a limit of 12 threads and 5 GB of memory for all searches together.

## In the order of use

| step | programs | what they do |
| --- | --- | --- |
| 1. start of a board | `src/mkstart.c` | saves the machine at the first frame of a level, from a movie and your ROM: `./mkstart MOVIE LEVEL data/L22.bin` |
| 2. the model | `src/model3.h`, `m3cpp.h`, `z80stub.h` | one board: Pac-Man, ghosts, dots, fruit and the blue time, made for the beam search |
| | `src/mc3.c`, `cmpm.c` | random plays, or one movie: the model against the emulator |
| | `src/pgraph.cpp`, `m256.cpp` | the maze as a graph; the dots of level 256 |
| 3. levels 21 to 255 | `src/beam21.cpp`; `cull21.sh`, `cross21.sh`, `tune21.sh`, `par21.sh`, `sum20.sh` | beam search for the shortest play that eats all dots and both fruits. Here no ghost can be eaten |
| 4. levels 1 to 20 | `src/beame.cpp`; `lev.sh`, `parl.sh`, `cull.sh`, `cross.sh`, `l6.sh`, `sum.py` | the same with all four ghosts at each energizer |
| | `keep.sh`, `climb2.sh`, `climbs2.sh`, `climbq.sh`, `climb6.sh`, `climbng.sh` | go on from the best play with other settings, and keep what is shorter |
| 5. level 256 | `src/beam256.cpp`, `turns256.c`, `chain256.c`, `tour2.py` | each life of the last level, then all of them in a row |
| 6. the whole game | `src/levels.c`, `tl.c`, `pause.c`, `chk.c` | where levels begin and end, where time is lost, what the pause depends on; checks one board in the emulator |
| | `src/splice.c`, `cut.c`, `build.c`, `final.sh` | put the best boards together from power-on. `final.sh` needs `PERFECT`, a movie with a perfect game, for the coin and the start |

`beam21` and `beame` take `START.bin OUT.mov WIDTH K SEED [NOISE] [THREADS]`; more settings are environment variables, named at the head of each file. The binaries `beam21h`, `beam21j`, `beam21k` and `beamei`, `beamek` were steps of one program; here they are all built from its last version.

## What was tested

All programs were compiled from this folder. `mkstart`, `pgraph`, `chk`, and `beam21` and `beame` with a very narrow beam were started for some seconds. The scripts passed a syntax check only.

## What is missing

- The saved starts (`data/*.bin`). They hold tables of the game; `mkstart` makes them from your ROM.
- The best boards (`lv/`, `data/*.mov`) that `final.sh` puts together. They are contained in the published recording; `cut` takes them out of it.
- The ROM.
