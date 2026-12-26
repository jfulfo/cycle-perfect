# Search programs for 3,337,380 points with one coin and the joystick

These are the research programs as they were used, not a finished product; the recordings do not depend on them.

**Build:** `sh build.sh` in this folder (Linux or WSL; gcc, g++, Python 3). The programs come into `bin/`, the search for the graphics card becomes `./dfs6r`; it is only built if `NVRTC` is set, see [the helpers](../../tools/search/pacman-gpu/README.md).
**Needs:** your own ROM set `pacman`; `PMROM=/folder/with/the/files`. The [emulator](../../tools/search/pacman-emulator/README.md) is shared by all Pac-Man results. The search needs an NVIDIA card, everything else only a processor.

## In the order of use

| step | programs | what they do |
| --- | --- | --- |
| 1. the rule | `src/hrule.h`, `play.h`, `waitev.c` | which pushes of the joystick a person could make in time; the model for card and processor; the moment of the addition in the emulator, with a simple model of the wait states as a choice |
| 2. the search | `src/dfs6.cpp`, `kdfs.cu` | goes through the tree of all plays that keep the rule, on the card, and looks for an energizer with a ghost on it and much work for the processor. Finds are played again in the emulator |
| | `src/htree.cpp`, `hstat.cpp` | the same tree on the processor: how large it is |
| | `coll.sh` | collects good beginnings |
| | `evo5.py` | goes on from the best events: same play up to some frames before, then every other play |
| | `one.sh`, `src/begin.cpp`, `dig2mov.cpp` | one beginning alone; writes a find as a movie |
| 3. tests of the search | `src/plant.cpp`, `follow.cpp`, `cuttest.cpp`, `cpuref.cpp`, `htest.cpp`, `known.sh` | events found on the processor must be found on the card; what the cuts lose; a known event as a test |
| 4. how exact must it be | `src/win.cpp`, `waitwin.cpp`, `evt.cpp`, `chk.cpp`, `cue.c`, `path.c` | the window of frames for each push, and what happens in the frame of the event |
| | `src/mkstarts.c`, `htol.cpp` | many natural starts of a level; all pushes moved at random in their windows |
| 5. the end of the level | `src/last.cpp`, `st60.c`, `st60L.c`, `lvpts.c`, `family.c` | the last pushes before the energizer, for 60 times of the coin and for other levels |
| | `src/lastpush.c`, `randp.c` | the width of the last push; a simulated person. `randp` gave the 699 of 4,200 plays |
| 6. the whole game | `src/mkL.c`, `splice.c`, `after.c`, `whole.c` | the levels before, the event on level 9 and the rest of a perfect game in one movie |
| | `src/score.c`, `l9score.c` | the score after each frame |

`evo5.py`, `coll.sh`, `one.sh` and `known.sh` read their files from environment variables: `START` (movie with the start of the level), `EVENT` (movie of the known event), `CARDLOCK` (lock file, so that only one program uses the card). Their results go to `local/`.

## What was tested

All C and C++ programs were compiled from this folder, and a few of the small ones started. The program for the card (`kdfs.cu`) is compiled only when a search starts; that was not done again. The scripts passed a syntax check only.

## What is missing

- The start movies, the lists of beginnings and the events between the steps.
- `evo.py` to `evo4.py`. The start of the published event was found with `evo4.py`; `evo5.py`, which found the event, is the same program with at most one wait in the play.
- The programs that draw the pictures of the page. The practice kit is in [`../practice`](../practice).
- NVIDIA's compiler package and the ROM.
