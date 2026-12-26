# The search programs for the first screen of Donkey Kong

These are the research programs as they were used, not a finished product. The recordings and the proof do not depend on them.

**Needed:** the four program files and the two sound files (`s_3i_b.bin`, `s_3j_b.bin`) of your own `dkong` set (US set 1) in a folder named by `DKROM`, gcc and g++ on a 64-bit PC, Linux or WSL. No graphics card.

```sh
export DKROM=/folder/with/the/files
sh build.sh        # in this folder; programs go to bin/, results to work/
```

`m_NAME` is built with the timing of MAME 0.289, `f_NAME` with the simple model (a sprite copy takes 8n+4 clocks), `r_NAME` with the waits at the video memory. The emulator is in [tools/search/donkey-kong-emulator](../../tools/search/donkey-kong-emulator/README.md), the Z80 core in `donkey-kong-22-6/src`. In all programs a movie is named without or with `.in` as in the first lines of its source, where the arguments are too.

**Compiled:** all of them. What they found was checked with other programs, see [the page of the result](../README.md#what-was-checked).

## 3,002,800 points

These programs run with the timing of MAME, as `m_NAME`. The file `snd.h` here is a slower version than the one that we used; with it these programs were compiled, but not compared with the recording, see [there](../../tools/search/donkey-kong-emulator/README.md).

| | program | what it does |
|---|---|---|
| 1 | `grow.c` | beam search for points from power-on |
| 2 | `hop_levels.c` | search over whole jumps, up to about frame 14,474 |
| 3 | `steady.c` | the long part: one jump in every 64 frames beside two standing fires. `XL=106 XR=118 LL=14 LA=2 LD=99 TARGET=2000000 m_steady IN OUT 500000 2 4 1 25`, then the same with seed 2 up to 3,000,000 |
| 4 | `rel.c`, `steer.c`, `phase.c`, `look.c`, `hash.c` | checks: every release of a barrel; is there an input that keeps the barrel back; the counters of the fires; the state along a movie; the hash that `mame/score.lua` prints |

## The round in the board model

Settings: `export PH=1175 XW=2 NM=1 HV=304`.

| | program | what it does |
|---|---|---|
| 1 | `r4_boot` (`boot.c`), `agree.c` | do several settings give the same game? From power-on they do not, so one setting was used |
| 2 | `grow.c` | the start: `r_grow - work/g11 9000 300 1 11 25` |
| 3 | `smash.c` | fetches the hammer and removes the two roaming fires: `FREE=1 BG=400 r_smash work/g11.in work/xa1 6840 200 3 1 180`; `scan.c` lists places to start from |
| 4 | `settle.c` | brings both fires to stand on one spot: `r_settle work/xa1.in work/z5 1000000 200 2 31 90` |
| 5 | `long.sh` with `beam.c`, `awards.c` | steady play from `work/z5.in` until the high score is 999,900; writes `work/a0.in` |
| 6 | `lap_waits.sh` with `beam.c`, `trip.c`, `hop.c`, `close.c`, `awards.c`, `cell.c` | builds a round of 589,824 frames and 1,000,000 points: a start, one trip on the ladders for each fire, one jump to the side if needed, steady play with exactly the missing points. `R=r BOOST=2 KB=40 KA=200 POOL=20000 CAP=3000 SD=0 sh lap_waits.sh work/a0.in work/lapa 2` |
| 7 | `meet_waits.sh` with `close.c` | the closing search, from another place 60 steps before the end: `sh meet_waits.sh work/lapa 2 1 40`. It found the two published rounds after 2,246 tries in 112 s and after 455 tries in 38 s |

`cls.c` and `absorb.c` are helpers: the walking class of Jumpman, and how long one changed input has an effect. The frame numbers in `meet_waits.sh` are those of our round. [../loop/real.cpp](../loop/real.cpp) checks the result and shares no code with these programs.

## The round in the simpler model, for the Lean proof

The same programs as `f_NAME`: `lap.sh` builds the round of 2,000,000 points, `f_hop` corrects the walking class, `meet.sh` closes it. `board.cpp` is a second program for this model that shares no code with the others: `bin/board ROMFOLDER MOVIE hash STEP` and `bin/board ROMFOLDER MOVIE cycle FROM TO ROUNDS`. `fhash MOVIE STEP` prints the same hash from the search emulator.

## Missing

- The faster `snd.h`, see above.
- The movies between the steps, and programs whose results are not on our pages: an earlier study of how often two games meet, and a round with another length of the sprite copy.
