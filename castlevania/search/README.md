These are the research programs as they were used, not a finished product; the recording or proof does not depend on them.

# Search programs: Castlevania

They start at frame 9,000 of the 4:34.431 run by eien86, sharkface and Challenger and look for a crash that the buttons of two controllers can lead to the ending. The recording is a list of buttons and plays in BizHawk alone.

## In order of use

| file | what it does |
|---|---|
| `rec.lua` | BizHawk 2.11.1: plays a movie and writes the state every 300 frames. `recordings/ending.bk2` will do: its first 9,000 frames are that run |
| `l8.sh`, `cl8.cpp` | look for play with very long frames in stage 5 |
| `five.sh`, `ovl3.cpp`, `ovl4.cpp` | go on from there to a crash that runs the buttons, and try some buttons |
| `allp.sh`, `allp.cpp` | try all 1,366,875 patterns of buttons for each saved crash. This found the published ending |
| `in2bk.py` | writes the found buttons behind the start of the run as a BizHawk movie |
| `tr3.cpp` | compares the instructions in the memory with a list from BizHawk |
| `state.hpp` | loads the states of `rec.lua` |

## Start

You need your own ROM of Castlevania (USA), Linux or WSL with g++, BizHawk 2.11.1 for the first step, and the emulator in [tools/search/nes](../../tools/search/nes). The scripts build the programs.

```
ROM=/path/cv.nes STATES=/path/states MOVIE=/path/m9000.inp bash l8.sh SECONDS 1
ROM=/path/cv.nes STATES=/path/states bash five.sh SECONDS 1 NREG NEND
ROM=/path/cv.nes STATES=/path/states bash allp.sh SECONDS NAME PARTS FILES
python3 in2bk.py OUT.bk2 FILE.in2 ../recordings/ending.bk2
```

`STATES` is the folder that `rec.lua` wrote (its variable `OUT`). `l8.sh` starts six programs at once, the other two as many as you say.

`m9000.inp` holds the number 9000 (four bytes, lowest first) and then one byte per frame, the buttons of the run from frame 9,000 on. Its script is not included; `padconv.py` in tools/search/nes gives two bytes per frame, of which the first one counts.

## What was tested, and what is missing

- All programs compile, the scripts have correct syntax. The searches were not run again.
- The way to the ending depends on what the picture chip answers at `$2004` while it draws. With the version of that time, 4 of 5 crashes landed as in BizHawk, so what the search finds must be tried in BizHawk.
- The recording does not reach the ending when the emulator here plays it from power-on (see [tools/search/nes](../../tools/search/nes)). The search starts from BizHawk's state at frame 9,000. It was not run again with this version of the emulator.
- Missing: the states (parts of the game's memory), the list of about 290 saved crashes, and the changed copy of `tools/clocked` of ratnes, which is the work of others.
