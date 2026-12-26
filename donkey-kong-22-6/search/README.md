# The search programs for Donkey Kong 22-6

These are the research programs as they were used, not a finished product. The recordings and the proof do not depend on them.

**Needed:** the four program files, and for `recording` also the two sound files (`s_3i_b.bin`, `s_3j_b.bin`), of your own `dkong` set (US set 1) in a folder named by `DKROM`, and gcc on a 64-bit PC, Linux or WSL. No graphics card. Each of the two folders is built with `sh build.sh` in it; programs go to `bin/`, results to `work/`.

**Compiled:** all of them. Test results below are from the time of the work.

## before-the-proof: the exhaustive search without enemies

`sh verify_all.sh` builds everything and runs the steps below, about 15 to 25 minutes on 3 threads. The emulator is [../src/dk.h](../src/dk.h).

| program | what it does |
|---|---|
| `model.h`, `key.h` | everything that moves Jumpman on the rivet screen, written again in C from reading the game's program. The places of the ladders are read from the running game |
| `boot.c`, `look.c`, `levels.c` | self-test; the state frame by frame; the time that each level gives |
| `sst.c`, `sstconv.py`, `run_sst.sh` | the Z80 core against SingleStepTests/z80, which you fetch yourself; `SST` = its folder `v1` |
| `difftest.c`, `difftest2.c`, `audit.c` | the model against the ROM in random play, without and with enemies; which memory cells the program reads and writes |
| `bfs.c` | the search: `bfs 27 1 4000 1106`, with a table of 1 GB. 57,065,041 states, at most seven rivets. `bfs 28 0 4000 1106`, with 2 GB, is the one without the two squares beside Kong: 71,547,521 states |
| `bfs_hash2.c`, `bfs_relax.c` | the same with another hash; the same with easier rules |
| `rombfs.c` | the same search again, with every step executed by the ROM and compared: `rombfs 27 1106 3` |
| `geo.c` | the least number of frames between any two rivets, and from it the bound of 1,290 frames |
| `hammer.c` | every state with a hammer: neither square can be smashed |
| `ifcheck.c`, `iface.h`, `startcheck.c`, `IfaceDump.lean` | tests of the tables of the theorem against real play, before the proof was finished: `ifcheck tables.txt play 300`, `startcheck tables.txt 100`. `IfaceDump.lean` prints `tables.txt` when `../../check.sh` has built the proof. One control of `ifcheck` uses a movie that is not here and says "no movie" |

## recording: levels 1 to 22-5, and seven rivets

These programs run with the timing of MAME 0.289. The emulator is in [tools/search/donkey-kong-emulator](../../tools/search/donkey-kong-emulator/README.md).

| | program | what it does |
|---|---|---|
| 1 | `maps.c` | walking distances on the four screens, only a guide for the search |
| 2 | `climb.c` | plays screen by screen from power-on, a beam search with the real enemies: `climb work/climb 8 600 116` (folder must exist) |
| 3 | `good2.c` | all states without enemies from which seven rivets are still possible in time; needs about 2.3 GB. `good.c` keeps only the fastest ways |
| 4 | `last_levels.sh` with `climb.c`, `arrive7.c`, `route7s.h` | 22-1 to 22-5 again and again with other random choices, then the search for seven rivets from each arrival |
| 5 | `robust7.c`, `robust7_narrow.c` with `route7.h`, `starts.py` | seven rivets from 400 coin times on a screen that was set up directly: the wide and the narrow search |
| 6 | `table.c`, `rivrun.c` | one line for each screen of a movie; varied test runs for the comparison with MAME |
| 7 | `cmp_ram.c` | compares our emulator with the memory that `mame.sh dump` writes: `cmp_ram INPUT TIME RAM` |
| 8 | `mame/` | `mame.sh` plays, records or writes down the memory in stock MAME (`MAME`, `ROMS`); `play.lua`, `watch.lua`, `dump.lua` belong to it. `bizhawk_play.lua` is the test in BizHawk, where the recording does not work |

## Missing

The tests by other people; the first try at the last screen in an earlier emulator, which made no part of the recording.
