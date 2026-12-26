# Search and test programs for the model of the real board

These are the research programs as they were used, not a finished product; the recordings do not depend on them.

**Build:** `sh build.sh` in this folder (Linux or WSL; gcc, g++, Python 3). Each program comes beside its source.
**Needs:** your own ROM set `pacman`; `PMROM=/folder/with/the/files`. Core of the searches is [`../../tools/search/pacman-emulator`](../../tools/search/pacman-emulator/README.md); `rob/` uses `multi_nc.c` from [`../../pac-man/search`](../../pac-man/search/README.md). No graphics card.

The finished model and its check are one folder up: `../pm.h`, `../play.c`, `../check.sh`, `../gate/`. The files here are the older working versions, which the searches need. `PMWAIT=0` (or another phase) turns the wait states on; `UNM` sets what a read without memory gives; `DIP=C9` is the factory setting.

## In the order of use

| step | programs | what they do |
| --- | --- | --- |
| 1. the model | `fast/pm.h` | the emulator with the wait states of the board |
| | `gate/fast.c`, `trace.cpp`, `mkload.cpp`, `t1.cpp` | bring it beside a model of the gates in the circuit diagram. The finished gate model and the comparison are in `../gate`; `chip/board.h` and `cpu.h` are an earlier version, for `t1` and `chip/net` |
| | `fast/mcyc.c`, `inclk.c`, `idlecmp.c`, `coal.c` | wait states for each instruction; when the inputs are read; the fast way through the waiting loop; whether the state at power-on matters |
| 2. compared with others | `zex/` | runs the test programs zexdoc and zexall in both processors; `asm.py` is a small assembler for tests |
| | `chip/net.cpp`, `chip.c`, `chip.h` | the transistors of a Z80 (perfectz80) in step with our board. Built only with `PERFECTZ80=/folder/of/perfectz80` |
| | `mister/cmp.py`, `ram.py`, `edge.py` | compare the output of the MiSTer core in a simulator with ours |
| | `fast/demo5.c`, `demo7.c`, `chase.c`, `scene2.c`, `ready.c` | times and places in the attract mode, for the comparison with films. `ready` also needs the switches: `fast/ready MOVIE C9` |
| 3. an event that survives the waits | `fast/evl.c`, `evat.c`, `cutev.c`, `evcsv.c`, `evat3.c`, `pick.py`, `fit.py`, `csv.sh`, `scan.sh` | events of the older searches, played again in this model on every level and for many times of the coin |
| | `fast/clk.py`, `dly.c`, `mkst.c` | the step of the game's clock; empty frames before the start |
| 4. levels without a doubtful read | `rob/one.sh`, `rob/model2.h`, `rob/plan.txt`, `rob/b.sh` | perfect levels on which no read without memory can change the play |
| | `fast/chkl.c`, `lvl.c`, `rdl.c`, `tun3.c`, `l256r.c` | test that, level by level |
| 5. the whole game | `fast/mg.c` | the levels and the event in one movie |
| | `fast/runmv.c`, `ans.c`, `one2.c`, `syn3.c`, `runl.sh` | play it with other answers of those reads and other delays |
| 6. a person | `fast/hum2.c`, `humA.sh` | simulates a person who plays the event with errors in time. These are the programs behind "A person's chance" in `../DETAILS.md` |

Example: `DIP=C9 PMWAIT=0 fast/runmv A.mov`, where `A.mov` is `../recordings/recording-a-3337680.inputs.gz`, unpacked.

## What was tested

All programs were compiled from this folder, `chip/net` with a copy of perfectz80. `runmv`, `dly`, `evl`, `t1` and `zex/fast` were started for some seconds. The scripts passed a syntax check only. The results of the comparisons are in [`../DETAILS.md`](../DETAILS.md) and [`../../MODELS.md`](../../MODELS.md); they were not run again for this folder.

## What is missing

- perfectz80, zexdoc and zexall, the MiSTer core, our corrected copy of its processor and the simulation around it: the work of others. `mister/edge.py` therefore has no input here.
- The events, starts and levels between the steps, and the times read from the films. The shell scripts name such files and do not run without them.
- The ROM.
