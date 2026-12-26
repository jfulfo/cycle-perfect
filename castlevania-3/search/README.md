These are the research programs as they were used, not a finished product; the recording or proof does not depend on them.

# Search programs: Castlevania III

They play from power-on with random buttons, remember the fastest way to every place, and go on from there: first room by room to the rooms that do not exist, then to a crash, then to one that runs into the ending.

## In order of use

| file | what it does |
|---|---|
| `chainng.py`, `ex.sh`, `ex.cpp` | explore room after room from a new game |
| `trk.sh`, `trk.cpp` | carry the end of a finished run over to another beginning |
| `dj.sh`, `dj.cpp`, `dj2.cpp` | look for the earliest way through the rooms to a crash (`PROG=dj2` for the second one) |
| `sh.cpp` | arrivals in the last room by random turns on stairs and at doors |
| `fa.cpp` | all short inputs after an arrival, and each kind of crash |
| `vz.sh`, `q7.sh`, `vz.cpp` | variants of a crash and of the buttons after it, judged by the running ending. This gave the fast recording |
| `trm.sh`, `trm.cpp` | keeps the same game in several emulators at once by harmless buttons. This gave the recording for both emulators |
| `fol.cpp`, `pw.cpp`, `dumpram.cpp` | checks: what follows without buttons; other memory and phases at power-on; the memory after every frame |
| `bh.sh`, `bh.lua.tpl`, `cmp5.py` | play the buttons in BizHawk and compare its memory with ours |

## Start

You need your own ROM of Castlevania III (USA), Linux or WSL with g++ and Python 3, and the emulator in [tools/search/nes](../../tools/search/nes). For `bh.sh` you need Git Bash on Windows and BizHawk 2.11.1.

```
export ROM=/path/cv3.nes
python3 ../../tools/search/nes/padconv.py ../recordings/ending.bk2 run.inp
bash ex.sh SECONDS PROCESSES TAG "start.inp"
bash dj.sh SECONDS TAG MAXFRAMES start.inp@FRAMES
bash q7.sh PROCESSES SECONDS TAG FILES
BIZHAWK=C:/BizHawk ROM=C:/cv3.nes bash bh.sh run.inp out 0 0 0 0
```

The other programs are built with `g++ -O2 -march=native -w -fpermissive -I../../tools/search/nes -o NAME NAME.cpp`; their first lines say how to call them. `dj.sh` starts ten programs at once. Our longer rounds used up to 14 processes.

## What was tested, and what is missing

- All programs compile, the scripts have correct syntax. `ex.sh`, `vz.sh` and `q7.sh` were started once for three seconds. The searches were not run again.
- The emulator here plays the fast recording from power-on to the last page of the ending, in the same frame as BizHawk (see [tools/search/nes](../../tools/search/nes)).
- **`trm.cpp` cannot do its work completely here.** Mesen's rules for the sample channel are missing, because they were written after its source (GPL 3). Only the different moment of the line interruption is left.
- The scripts set `EXPB=1`: BizHawk's answer on the open bits of the controller ports with this cartridge. The usual answer is another one.
- Missing: the button files of the stages in between.
