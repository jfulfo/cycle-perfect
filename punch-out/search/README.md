# Punch-Out!!, the whole game: the programs that found the changed fights

These are the research programs as they were used, not a finished product; [the movie](../movies/punch-out-real-time.bk2) does not depend on them. It is a changed version of a run by McHazard, and [the page](../README.md) says which part is whose.

You need: Linux on a PC processor, g++, Python 3 and your own copy of the game (American, revision PRG1) at `roms/punchout.nes` in the top folder of this repository, or anywhere with `ROM=/path/to/file`. Start everything in this folder. The searches took 3 to 5 GB of memory with 3 or 4 threads.

    sh build.sh

`build/` and `local/` then hold parts of the game. Do not pass them on.

## The steps that made the movie

`whole_game.sh STEP` has them, 0 to 9. This script was put together afterwards from the scripts and commands that were used, with the same settings. It needs the buttons of the published run, which is not included: `mkdir -p local; python3 tools/bk2in.py PUBLISHED.bk2 local/tas.in`.

| step | program | what it does |
|---|---|---|
| 0 | `snap`, `publine` | memory after every picture of the published run; stretches of it as lines to follow |
| 1 | `rushko2`, `tail`, `menus` | Piston Honda II: the punch into the rush at 1:00, by random play; then the way to the next bell |
| 2 | `realfollow` | the published hits of the next fights, with buttons that give the same luck again |
| 3 | `realbeam` | Don Flamenco II: the get-up with 72 health |
| 4 | `bfs` | his second leg: search in a relaxed model, where luck is free; a million states a layer, the rest dropped |
| 5 | `cleanline`, `realfollow` | the line found, with real buttons and real luck |
| 6, 7 | `bfs`, `bfs_vb` | his third leg; the last part with a bound on the damage still possible instead of dropping states |
| 8 | `menus`, `realfollow` | the published hits of Mr. Sandman, Super Macho Man and Mike Tyson |
| 9 | `clocks.py`, `tobk2.py` | clock times of all fights; the buttons as an input log for BizHawk |

Step 2, 5 and 8 use several threads, and the result of a run may differ in single buttons. Step 3 may need another seed (`SEED=3` and so on) before step 5 can follow.

## The programs

- **`src/`**: the emulator of the console (`nes.hpp`, `cpu.hpp`), the game's fight program alone (`sim.hpp`), the relaxed model (`relax.hpp`), what a state is and which states count as equal (`key.hpp`, `canon.hpp`). `cpu.hpp`, `sim.hpp` and `fastrx.hpp` are the same as in [the Tyson search](../../punch-out-tyson/src); the others differ, because they serve all 14 fights.
- **`tools/genrx.cpp`** makes a fast version of the game's fight program from your ROM file, `build/fastrx.inc`.
- **`tools/mkpw.py`** makes the button file that leads to a fight by password.
- **Reading a run:** `tasfights` (every hit of every fight), `hitseq.py`, `clocks.py`, `drawn.py`, `realtime.py`, `kdt.py`, `linediff.py`, `linecheck`, `reline`.
- **Where real time can be won:** `between` (from fight to fight), `countluck` (length of the counts), `endphase`, `endluck`, `afterhit`, `stay` (the wait after the last hit).
- **Tests:** `simall` (fight program alone against the full emulator), `rxall` (relaxed model against it), `keyall` and `canonall` (what a state is, equal states), `simvs`, `ramcmp` (our emulator against a memory log of another one). `rxtest` for the fast version is in [the Tyson folder](../../punch-out-tyson/search).

The first lines of each program say how to start it.

## What was tried here

Everything was built with `build.sh`, and all scripts passed a syntax check. Steps 0 and 1 were run again and gave the same files as before. Steps 2 and 3 were run again and ended on the same pictures with the same health and clock, with other buttons in places. The other steps were not run again from this folder.

## What is missing

- **The published run**, and our input file: get the first from [TASVideos](https://tasvideos.org/4226M); the second is in the movie (`bk2in.py` takes it out).
- **Searches of other fights** that found nothing better, and the versions for the graphics card that belong to them.
