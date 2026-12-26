These are the research programs as they were used, not a finished product; the recording or proof does not depend on them.

# Search programs: Super C

They look for a frame with so much work that the interruption falls between the two steps of a switch, then for button bytes that close the circle, and then type our program.

## In order of use

| file | what it does |
|---|---|
| `hunt8.cpp` | plays the game with two players and looks for late interruptions in the sound routine |
| `duo1.cpp` | plays level 1 with the timing of BizHawk and of Mesen at once, and goes on only where both agree |
| `duo5.cpp`, `duo10.cpp` | from there: a death at the worst moment, and more work for that frame, by buttons only |
| `surv2.cpp` | does a hit land, and do the buttons run? |
| `design3.cpp` | buttons for the frames after a hit that lead to the credits. This gave the recording of the credits |
| `closer.cpp` | buttons that close the circle |
| `mkprog2.py`, `prog.cpp` | make our own program, and type it with the two controllers. This gave the recording of the text |
| `twoplay.cpp`, `verify.cpp`, `noise3.cpp`, `crstate.cpp`, `dmcmeas.cpp` | checks: the same in both timings; does the hit land; random answers of the picture chip; the state in the credits; the sample player |
| `bhrun.sh`, `bhtrace.sh`, `cmpbh.cpp`, `tr2.cpp` | the memory and the instructions in BizHawk, compared with ours |
| `mes.sh`, `mes.lua`, `cmpm.py` | the same buttons in Mesen, compared with BizHawk |
| `cmp.lua`, `cmppix.py` | pictures of our credits and of the normal ones, compared |
| `duo.hpp`, `stall.hpp`, `chain.hpp`, `pokes.hpp` | common parts |

## Start

You need your own ROM of Super C (USA), Linux or WSL with g++ and Python 3, and the emulator in [tools/search/nes](../../tools/search/nes). Build each program like this; its first line says how to call it:

```
g++ -O2 -march=native -w -fpermissive -I../../tools/search/nes -o duo1 duo1.cpp
./duo1 superc.nes SEED SECONDS OUT
PA=150 ./duo5 superc.nes SEED SECONDS OUT RUNS.inp
CUTN=600 ./duo10 superc.nes SEED SECONDS OUT RUNS.inp
./design3 superc.nes SEED SECONDS OUT HITS.inp
./closer superc.nes SEED SECONDS OUT HIT.inp
python3 mkprog2.py
./prog superc.nes CLOSED.inp prog2.bin OUT.inp 900
```

We ran `duo1` and `design3` with four seeds for 120 seconds each. `duo5` had 600 seconds, `duo10` 110 and `closer` 35. The translated blocks (see tools/search/nes) made them faster but are not needed.

`bhrun.sh` and `bhtrace.sh` need Git Bash on Windows, `BIZHAWK` (the folder of BizHawk 2.11.1) and `ROM`; `mes.sh` needs `MESEN` (the folder of Mesen 2.1.1) and `ROM`.

## What was tested, and what is missing

- All programs compile, the scripts have correct syntax. `mkprog2.py` makes our program again, byte for byte. The searches were not run again.
- The emulator here plays the recording of the credits from power-on to the call that starts them, in frame 4,799 as in BizHawk. It was stopped there (see [tools/search/nes](../../tools/search/nes)).
- **The timing of Mesen is missing**, because it was written after its source (GPL 3). The programs still play every game twice, but here both machines have the timing of BizHawk.
- Missing: the button files of the stages in between.
