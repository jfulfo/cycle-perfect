# The tools for Pole Position

These are the research programs as they were used, not a finished product. The recording does not depend on them.

**The search in `race/` does not compile without two files that are not here, `car.hpp` and `traffic.hpp`: they are the game's own rules for the car and for the traffic, carried over from its program step by step, and we do not publish translated parts of the game.** What they have to do is [below](#the-two-missing-files). The emulator in `emulator/` and all other tools are complete.

**Needed:** MAME 0.289, your own set `poleposa2`, bash (Git Bash on Windows), Python 3, and g++ for the emulator.

```sh
export MAME=/path/to/mame ROMS=/folder/with/the/sets
bash mame/run.sh poleposa2 20        # once: the game sets up its battery memory in the current folder
```

The settings come from [../cfg](../cfg/poleposa2.cfg).

| | program | what it does |
|---|---|---|
| 1 | `mame/record.lua` | a simple autopilot drives, and the memory of both Z8002 is written down in every frame. `OUT=NAME mame/run.sh poleposa2 SECONDS` |
| 2 | `dabtest.py`, `mame/logadds.lua` | the wrong decimal addition in MAME 0.289, against the rule in Zilog's manual and a capture from a real chip. You fetch `z8000dab.h` (MAME) and the capture (`golden/z8001` of github.com/tpaxia/z8000_test) yourself |
| 3 | `ideal.py` | points and time of an ideal lap, from the curve table in your ROM: `ideal.py FOLDER_OF_SET_poleposa1` |
| 4 | `emulator/` | our emulator of the two Z8002. `check NAME 0` starts from a recording of `record.lua` and compares all 12 KB of their memory with MAME in every frame: `I1=-2 I2=-4 ALL=1 check NAME 0`; with `RIGHT=1` it adds correctly |
| 5 | `race/straight.cpp`, `race/beam.cpp` | the best use of gear and gas on a straight; the fastest way of the car alone |
| 6 | `race/tbeam.cpp` | the search for the published game, with the other cars. Qualifying lap: `QUAL=1 WIN=300 MAXB=6000 GE=61 IDLE=540 tbeam REF.ram 121 1 qw540.txt`; race: `WIN=300 MAXB=12000 GE=61 tbeam qw540.ram 3600 4 r_qw540w.txt`. The race needs about 1.4 GB. `GE` names the ticks in which the lever must stay; `lag.sh` prints the ones to add |
| 7 | `race/carcheck.cpp`, `race/trafcheck.cpp`, `race/play.cpp` | the models of the car and of the traffic against every recorded frame; a list of inputs in the emulator |
| 8 | `mame/lag.sh` with `mame/replay.lua` | MAME reads the lever one or two ticks late; this finds for a list of inputs when to move it. What it prints behind `OK` goes into `QNAME.lag` or `RNAME.lag` |
| 9 | `mame/game.sh` with `mame/replay.lua` | the whole game from two lists (qualifying lap, race): `game.sh QNAME RNAME OUT STARTFRAME`; then every tick is compared with the lists and the score is added up |
| 10 | `div.py`, `scorelog.py`, `start.py`, `count.py`, `when.py` | the comparison; the sum of all points as whole numbers; the start of the race; which cars were counted; when a memory cell changes |

A list has one line for each tick: number, wheel, gas, brake, lever, and behind a `|` what the model predicts. The lists were written by the search and are not here; [../controls.txt](../controls.txt) and [../model.txt](../model.txt) hold the published game in another form.

## Building the emulator

```sh
cd emulator; g++ -O3 -march=native -std=c++17 -o check check.cpp machine.cpp
PPROMS=/folder/with/the/sets DAB=/path/to/z8000dab.h ./check NAME 0
```

`PPROMS` is the folder that holds the set as a folder `poleposa2`; `z8000dab.h` is MAME's file, for the adding as MAME does it. The behaviour of the processor and the clock counts follow MAME's own files; their authors and license are in [emulator/LICENSE-MAME.txt](emulator/LICENSE-MAME.txt).

The programs in `race/` were built with `g++ -O3 -march=native -std=c++17 -include map -include string -include cstring -pthread -I../emulator -o NAME NAME.cpp ../emulator/machine.cpp`, with the two missing files beside them.

## The two missing files

| file | what it holds |
|---|---|
| `car.hpp` | `struct Car`, the player's car alone. `load(ram)` takes it from the shared memory. `tick(rules, wheel, gas, brake, high, qualifying, count, puddles)` moves it by one tick: wheel step, gas and brake 0 to 7, high gear or not, qualifying lap or race, the tick counter, which of the three puddles lie on the road. `rulesFrom(rom)` reads the tables of the bends, the engine and the grip from your ROM. `pedal(byte)` turns the byte of a pedal into 0 to 7 |
| `traffic.hpp` | `struct Traffic`, the seven other cars. `load(ram)` as above. `tick(curve, y, x, speed, clock)` moves them by one tick, with the player's place and speed and the clock of the race: new cars, their speed and lane, cars among themselves, which are counted, a touch with the player, the random number |

Whoever wants to write them again finds the rules in the programs of the two Z8002, and `carcheck` and `trafcheck` say in which tick a model is wrong.

## Tested

**Compiled:** the emulator. The programs in `race/` were syntax-checked, with the two missing files added. On 26 December 2026 the scripts in this folder played our lists of the published game in MAME: 11,001 ticks, 0 different, 68,612.28 points. `ideal.py` and `dabtest.py` were started too.
