# Search programs for 3,379,260 points

These are the research programs as they were used, not a finished product; the recordings do not depend on them.

**Build:** `sh build.sh` in this folder (Linux or WSL; gcc, g++, Python 3). The programs come into `bin/`, those for the graphics card into `gpu/local/`. The card search is only built if `NVRTC` is set, see [the helpers](../../tools/search/pacman-gpu/README.md).
**Needs:** your own ROM set `pacman`; `PMROM=/folder/with/the/files`. The [emulator](../../tools/search/pacman-emulator/README.md) is shared by all Pac-Man results. Set `DIP=CD` for the games with five lives.

Each program says in its first lines what it does and which arguments it takes. Movies are plain files with two bytes for each frame, as `../recordings/*.inputs.gz` after unpacking.

## In the order of use

| step | programs | what they do |
| --- | --- | --- |
| 1. a perfect game | `perfect/chain2.c` | plays perfect levels one after the other, by random search in the model |
| | `perfect/route21.c`, `reuse.c`, `repeat.c` | find and test one route that serves for all levels from 21 to 255; `tstat.c` measures how late an event on it would be |
| | `perfect/last256.c` | level 256, to the end of the game |
| | `src/build_nc.c` | joins these parts to one game with one coin: 3,333,360 points |
| 2. the bug | `src/digits.c`, `fact.c`, `expect.c`, `vfy.c` | the game's own addition, interrupted after each instruction; what was added in which frame |
| | `src/modelcheck2.c` | random plays: `model2.h` against the emulator |
| 3. where it can happen | `src/enstat.c`, `bluetime.c` | how late in the frame the energizers of a movie are added |
| | `src/nodeath.c`, `starts5.c`, `beam70.c` | search on the processor for a late addition with a ghost on the energizer |
| | `gpu/src/sweep.cpp` with `play.h`, `sdef.h`, `ksearch.cu`, `kbeam.cu` | the same search on the graphics card; `gpu/series.sh` starts it in pieces of at most a minute, `gpu/plan.sh` names the starts |
| | `gpu/src/modeltest.cpp`, `modelgpu.cpp`, `kmodel.cu` | the model of the card against `model2.h`; `scorerun.c` prints the score at the end of a movie |
| 4. choose the levels | `gpu/src/xfer.cpp`, `cutin.cpp` | the same joystick play on other levels |
| | `src/near.c`, `extra.c`, `tools/addp.sh` | which more ghosts can be eaten after the event |
| | `tools/bestr.py`, `bestx.py`, `bestset.py`, `pairs5.py`, `pairset4.py`, `pair14.py`, `twohits.py`, `wish_all.py`, `windows.py` | arithmetic: which wrong additions fit into one game, so that the score is right before each |
| | `src/evx.c`, `multi_nc.c`, `tools/st14.sh`, `try14.sh`, `cut14.py`, `splice14.py`, `dhcut.py` | cut the event out and finish its level with all dots, ghosts and fruits |
| 5. the whole game | `src/clockfit.c`, `gaingame.c`, `multigame.c` | choose the time of the coin and put the levels together; the games with one wrong addition |
| | `src/multigame2.c` | the same with two events on one level. `build.sh` makes it from `multigame.c` with `tools/mk2.py` |
| 6. tests | `tools/controls.py` | makes the controls: the coin or one input changed, one wrong addition less each time |
| | `src/tol.c`, `tol2.c`, `tol16.c`, `human.c`, `tools/tolfive.py` | how exactly the coin and the joystick must be hit |
| | `mame/check.sh`, `hash.lua`, `cmp.lua`, `hashcmp.c`, `total.py` | plays a movie in MAME (`MAME`, `ROMS`) and compares the memory with our emulator in every frame |

The last step of the published game was

    DIP=CD bin/multigame2 PERFECT.mov plan-3379260.txt OUT.mov 700 1

`PERFECT.mov` is `../recordings/pacman-one-coin-perfect-3333360.inputs.gz`, unpacked. `plan-3379260.txt` has one line for each event: level, movie from which the level is taken, dot, kind. The eight movies in `sources/`, one for each level that the plan names, are our own recordings: each has the inputs of a game up to the end of that level. This step was run again from this folder: it took 38 seconds, and `OUT.mov` was the published game, byte for byte.

## With coins during play

`coins/` has the older search, for the games of 3,340,670 and 3,350,500 points, whose wrong additions come from coins during play: `climb_old.c` and `aim6.c` look for the ghosts, `route.c`, `transplant.c` and `check.c` for a way to that level, `race.c`, `race.sh`, `coins.c` and `coins2.c` for the time of the coins, `multi.c` with the `plan*.txt` for several gains in one game, `after_event.c`, `plan.py` and `coins_out.py` for the choice and the output.

## What was tested

All C and C++ programs were compiled from this folder. The programs for the card are compiled only when a search starts; that was not done again. The scripts passed a syntax check only.

## What is missing

- The movies between the steps (starts, events, finished levels), apart from the eight in `sources/`. `gpu/series.sh`, `gpu/plan.sh` and several files in `tools/` name such files, so they do not run as they are. They show what was done.
- Earlier numbered versions of the searches, and a first version for the card that worked with tables from the ROM.
- NVIDIA's compiler package, MAME and the ROM.
