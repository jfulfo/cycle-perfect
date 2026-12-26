These are the research programs as they were used, not a finished product; the recording or proof does not depend on them.

# Search programs: Contra

The first part looks for the shots that write the small program into the memory. The second part looks for a chain of frames with so much work that the processor lands in it.

## In order of use

| file | what it does |
|---|---|
| `legal.py` | lists where instructions begin, from your ROM and the [labelled listing by vermiceli](https://github.com/vermiceli/nes-contra-us), commit 687d651, which you must get yourself. It also writes `labels.json` |
| `runF.sh`, `nestA2.cpp` | play a level and keep moments with much work |
| `cutw.cpp` | cuts runs from the moment when player 1 has the machine gun |
| `setup2.cpp`, `setup3.cpp` | look for the shots that leave the right numbers behind |
| `pins.cpp`, `varsh.cpp`, `varsh2.cpp` | put in a pause; change the shots of player 2 |
| `nb.sh`, `nz.sh`, `beamp23.cpp` | the wide search for the chain, from many starts |
| `auton3.py` | runs it in generations, each from the best of the ones before. This gave the recording |
| `judge2.cpp`, `exact.cpp`, `after.cpp`, `ltrace.cpp` | checks: does the ending come; the plain runner; what follows; the last instructions |
| `ctl.cpp`, `ctl2.cpp` | every change of one button, and of two |
| `cmpev.cpp`, `bh.sh`, `bh.lua.tpl` | the memory after every frame in BizHawk, compared with ours |
| `force3.cpp`, `slide.cpp`, `base.cpp` | tests that set things by hand, to see what is possible. No recording comes from them |
| `common.hpp`, `contra_frame.hpp`, `keep.hpp` | common parts |

## Start

You need your own ROM of Contra (USA), Linux or WSL with g++ and Python 3, and the emulator in [tools/search/nes](../../tools/search/nes).

```
for p in *.cpp; do g++ -O2 -march=native -w -fpermissive -I../../tools/search/nes -o ${p%.cpp} $p -lpthread; done
python3 legal.py contra.nes contra.starts /path/nes-contra-us
SLO=2 SHI=3 DMAX=60 ./setup3 contra.nes contra.starts SEED SECONDS OUT FILE.ev@FRAME
```

The last round, which found the published recording:

```
KFR=78 FF=3484 QS=0.6 QF=3472 LA=3487 SCR=0.5 XV="NE1.v NE3.v" LV=0.7 T0=3485 DUMP=3485 DUMP2=3493 KD=85 DN=600 LP=3 LS=4 EF=3488 FR=3484:1,3483:1,3482:1,3479:1,3478:2,3476:1,3475:2,3473:1,3472:1,3469:1 LB=1 NW=35000 W=50000 PROG=beamp23 python3 auton3.py NS 5 6 9 3456 NS1 NS2 NS3 NS4
```

The wide search starts many processes and is heavy.

## What was tested, and what is missing

- All programs compile, the scripts have correct syntax. `legal.py` makes our list again, byte for byte. The searches were not run again.
- `beamp23` is the last of a row of versions. The rounds before the last two used earlier ones (16, 18, 20, 21, 22), which are not included.
- The emulator here plays the recording from power-on into the ending, in the same frames as BizHawk (see [tools/search/nes](../../tools/search/nes)). The search had its own copy of the emulator; this one replaces it, and for that one start value was added in `common.hpp`.
- Missing: the list of instruction starts, and the button files of the rounds in between (the `.ev` and `.v` files that the commands name).
