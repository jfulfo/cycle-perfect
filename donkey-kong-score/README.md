# Donkey Kong (arcade): 3,002,800 points on the first screen, tool-assisted

**A tool-assisted game of arcade Donkey Kong, US set 1 (MAME set `dkong`), scores 3,002,800 points without leaving the first screen.** It starts at power-on, on one coin, with inputs only, in the unchanged program. After 71 seconds no barrel comes any more, and Jumpman jumps over two standing fires for almost three hours without losing a life. After 2 hours and 57 minutes, at frame 645,514, we stopped it; nothing in the game did. **There is no known upper limit to the score this way.**

**In our model of the arcade board, the first screen can even be played for ever:** a round of 2 hours and 42 minutes adds 1,000,000 points and brings the whole machine back to the same state. [See below](#played-for-ever-in-our-model-of-the-board).

**Status: TESTED**, the game in stock MAME 0.289, the round in our model. The best tool-assisted score that we knew of before is 2,010,900, by [Matthew Tecchio](https://www.youtube.com/watch?v=Uuv2kWmQ4CI), in a complete game through all levels up to 22. The idea of staying on the first screen, and the way to hold the barrels back, are [the work of others](#what-is-not-ours).

The first version of this page, earlier on 25 December 2026, had 2,030,800 points. That game is the first two hours of this one: its 438,154 frames are the same.

## Limits of the game with 3,002,800 points

- **A program picked every input, frame by frame**, so the score cannot be compared with one made by hand. The best of those that we know of is 1,272,800, by Robbie Lakeman in 2021.
- **It is a recording for MAME.** The timing of a real board may differ a little, and then a fixed list of inputs soon stops working.
- **It does not repeat exactly.** Each stretch was found by a search. The time counters that we know of start again instead of running out, nine times in this game, and we see no reason why it should have to stop; a proof for MAME we do not have.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## How it works

The last barrel leaves at frame 4,329, 71 seconds after power-on. After that no barrel comes for 641,185 frames (2 hours 56 minutes), the bonus timer stands still at 2,500, and Jumpman jumps over two standing fires, for 300 points each time.

- **Donkey Kong can be made to wait.** On this screen the bonus timer counts down only when a barrel is released. Once it is at half or below, a barrel that is due is released only if a counter in memory (`6019`) is odd at the moment when the game looks. That counter runs in the time that the program has left over in each frame, and this depends a little on what the player does. Our program chose the inputs so that the counter was even all 94,104 times the game looked after the last barrel.
- **Two fires stand still.** From difficulty 3 on, two of the fires may enter a mode in which they stop for a while. Whether they stay is again decided by a random byte that depends on the inputs. Both stand on one spot on the bottom floor.
- **The two other fires are out of the way**, on the top floor. By the code of the program, fires that high take no ladder down.
- **The difficulty does not grow for ever.** Its counter has 8 bits. After 65,536 frames (18 minutes) it starts again, and the difficulty falls from 5 to 1. This happens nine times in the recording.

The game shows six digits. They start again at 0 at frames 218,217, 431,588 and 644,903, so the last screen shows **002800**. 3,002,800 is the number of points really awarded.

| points awarded | frame | time from power-on | digits on the screen |
|---:|---:|---|---|
| 500,000 | 111,588 | 0:30:41 | 500200 |
| 1,000,000 | 218,217 | 1:00:00 | 000000 |
| 1,500,000 | 324,902 | 1:29:20 | 500100 |
| 2,000,000 | 431,588 | 1:58:41 | 000200 |
| 2,500,000 | 538,212 | 2:28:00 | 500000 |
| 3,000,000 | 644,903 | 2:57:20 | 000100 |
| 3,002,800 | 645,514, the end | 2:57:31 | 002800 |

## How to replay it

You need [MAME](https://www.mamedev.org) **0.289** and your own ROM set `dkong` (US set 1). The game is not included. In this folder, on Windows in Git Bash:

```sh
export MAME=/path/to/mame ROMS=/folder/with/dkong.zip
sh mame/run.sh movies/score_3m.in NEWFOLDER            # no window; prints what happens and the points
python3 tools/addup.py NEWFOLDER/awards.txt            # adds up all awards
```

**The control.** `DKX=400000 DKN=405000 sh mame/run.sh movies/score_3m.in NEWFOLDER` leaves the stick and the button alone from frame 400,000 on. A barrel comes at frame 400,008. The same was done at two earlier places, with a shorter recording that has the same first 44,938 frames: left alone from frame 20,000 on, a barrel comes at 20,007, and from frame 30,000 on at 30,024. So it is the player's input that holds the barrels back.

## What was checked

| check | result |
|---|---|
| the whole game in stock MAME 0.289, inputs through its input ports, by the agent that made it; the script only reads | 3,002,800 points at frame 645,514, 4 lives, still on the first screen |
| the same by the coordinating agent, with a separate script | the same |
| the same by a third agent with `mame/run.sh` from this folder, and the control from frame 400,000 on | the same, the same log of awards, and the same hash as in our emulator; in the control a barrel comes at frame 400,008 and at frame 405,000 no life is left |
| MAME's log of all 10,024 awards ([movies/score_3m_awards.txt](movies/score_3m_awards.txt)): 37 of 100, 9,972 of 300 and 15 of 500 points, added up as whole numbers | 3,002,800; before every award the sum agrees with the score in memory |
| our own emulator against MAME, over the whole game | the same hash of work memory and screen memory at every interrupt |

## Played for ever, in our model of the board

**Donkey Kong's first screen can be played for ever, in our model of the arcade board.** A round of 2 hours and 42 minutes, tool-assisted like the game above, adds 1,000,000 points and brings the whole machine back to the same state, byte for byte. We played it five times in a row. The model follows Nintendo's circuit drawing; the round has not been played in MAME or on a real board.

**Status: TESTED.**

- **The way there:** 1,082,291 frames from power-on, about 4 hours and 58 minutes, with 2,012,800 points.
- **The round:** 589,824 frames. No life is lost and the bonus timer makes no step, so no barrel comes. Once in each round each of the two fires is sent up the ladders and back, which brings its own counters back to where they were.
- **The score** on the screen has six digits and turns over; we count the points that the program adds. In this model there is no highest score.

### The board and our model

**The model draws the first screen as a real board does.** On the arcade hardware it takes three frames, and at the end of the first one five girders stand along the right side of the screen; MAME 0.115 has three there. This was measured by Tanner Fokkens in the [New technical analysis](https://perfectpacman.com/2022/09/06/new-technical-analysis/) of 6 September 2022. Our model needs three frames too and has five girders there after the first. Without the waits at the video memory it needs only two, with parts of all seven girders in the first. So the real board supports the waits. It does not decide the two open clocks below: with every choice of them the picture is the same.

![The main board as our model has it: one crystal and one counter chain drive the Z80, the interrupt and the WAIT flip-flop; the 8257 copies the sprites; two parts have one open clock each; the sound board and the picture output are left out](loop/board.svg)

![One line of the picture has 192 processor clocks, and in 60 of them the processor may use the video memory; otherwise it is held until the free part begins; in the 40 blank lines of each frame the memory is always free](loop/timing.svg)

Both pictures are our own, made from what we read in Nintendo's drawing TKG4-13. The drawing itself is [at the Internet Archive](https://archive.org/details/arcademanual_Donkey_Kong_Schematics_TKG4).

| part of the board | what the drawing says | in [real.cpp](loop/real.cpp) | how it was checked |
|---|---|---|---|
| clock and picture | one crystal and one counter chain: 384 dots by 264 lines, 2 dots for each clock of the Z80, so 50,688 clocks a frame | `frame()`, `b.t` | against the program that found the round, see below |
| waits | an access to `7400` to `77FF`, read or write, is held while the picture uses the video memory. It is free at dots 258 to 377 of each line and in the 40 blank lines | `vw()`, `freeAt()` | against the real board, see above |
| the place in the line at which the line counter steps | dot 304, as we read it. A [rebuild of the board](https://github.com/MiSTer-devel/Arcade-DonkeyKong_MiSTer) in programmable logic has 288 | `HV` | with 288 the recording loses its first life at frame 2,204 |
| sprite copy | an 8257 chip stops the Z80 and moves each byte in two steps of 4 clocks through a latch. By our calculation from the timing of the chips 2 or 3 clocks come on top: **open clock** | a write to `7D85` in `wr0()`, `XW` | we use 2; with 3 the first life is lost at frame 2,010. All copies on the way and in the round fall into the blank lines, where the chip does not wait |
| interrupt | only from the start of the blank lines. The Z80 sees it at clock 1 or 2: **open clock** | `frame()`, `NM` | we use 1; with 2 the first life is lost at frame 2,239 |
| end of the reset | set by a resistor and a capacitor, so it can fall on any clock of a frame | `PH` | 1,056 moments tried, spread evenly: with 20 of them (1.9 %) the first 16,000 frames go as they should |
| memory and inputs | program ROM, work RAM, sprite RAM, video RAM, stick, coin and start | `rd0()`, `wr0()` | a read above `6000` where the board has nothing stops the program; none came |
| the Z80 | | `step1()` | against the program that found the round, whose Z80 gave the same memory as MAME in the whole game with 3,002,800 points |
| sound board | a crystal of its own, and no line back that could stop or interrupt the Z80 | left out | |

The Z80's refresh register and two hidden registers are left out too. For another value of an open clock, or another kind of reset, a new recording would have to be found.

**Why not in MAME?** There the length of a sprite copy changes with the way the emulator divides its time, and by our calculation its clocks do not return to the same position after a round.

### What was checked

| check | result |
|---|---|
| the round five times in a row in [loop/real.cpp](loop/real.cpp), by the coordinating agent and again by the agent that prepared this page | after each round the same complete state: work, sprite and video memory, the registers of the processor and of the sprite copy, and the place in the frame; 1,000,000 points each time |
| a second recording, with the same first 489,296 frames and then found with other random numbers (its round begins with 2,014,300 points) | the same, five times |
| `real.cpp` against the program that found the round; they share no code | the same work memory and video memory after every one of the 1,082,291 frames |
| controls: one input changed in the first recording, one round | with frame 1,087,291 or frame 1,500,000 changed, the state does not come back and lives are lost; with frame 1,100,000 or frame 1,300,000 changed, it makes no difference: many single inputs have no lasting effect |

```sh
cd loop
bash check.sh /folder/with/your/four/ROM/files        # both recordings, five rounds each; g++ and xz needed; about 5 minutes
LOOPS=a CHANGE="1500000 0" bash check.sh /folder/with/your/four/ROM/files 1      # a control
XW=3 LOOPS=a bash check.sh /folder/with/your/four/ROM/files 1                    # another value of an open clock
```

### The proof is for a simpler model only

The Lean proof covers only the simpler model. That model has no waits at the video memory, and a sprite copy always takes 8 clocks for each byte and 4 more. The theorem says: after 329,992 frames and then any number n of rounds of 589,824 frames, the machine is in one and the same state, and 1,153,500 + n x 2,000,000 points have been added. Status: PROVED (trusts compiler), [loop/proof](loop/proof/DKL/Loop.lean). Its inputs are others than those of the round above. `real.cpp`, set to the same simple rules, gives the same work memory and video memory as the Lean model after every one of its 919,816 frames. `bash loop/proof/check.sh /folder/with/your/four/ROM/files` builds it, in about 5 minutes with one thread; it needs [elan](https://github.com/leanprover/elan).

## What is new, as far as we found

By our searches of 24 and 26 December 2026: the demonstration in the unchanged game, from power-on, at full difficulty, and past the points where the difficulty starts again.

We found no earlier round that repeats exactly, in any model. That does not prove that there is none.

## What is not ours

- **The idea and the way:** Jeffw, on the [Donkey Kong Forum](https://donkeykongforum.net/index.php?topic=688.msg12492#msg12492), 9 December 2013. With perfect control of the random numbers there is no upper limit on the first screen alone: Donkey Kong pauses again and again and never releases a barrel, and the fireballs give the points. For that, the lowest bit of the random number has to be 0 in 5 frames in a row out of every 32. The post calls it extremely tedious and shows no game.
- **The first tries that we know of:** Kosmic, [DK 1-1 TAS demo](https://www.youtube.com/watch?v=06UrBQ3TO1I) of 19 February 2025, an attempt that failed, and [Beyond the Donkey Kong Kill Screen](https://www.youtube.com/watch?v=kMiKd9Dzvow), where it was done in an edited game and the attempt in the real one was stopped by the rising difficulty.
- **A longer description of how to hold barrels back**: public since 31 January 2025, [pastebin.com/WXR5iy7t](https://pastebin.com/WXR5iy7t).
- **The best earlier tool-assisted score that we know**: 2,010,900, by Matthew Tecchio, 27 October 2026.

The rivet screen of level 22, which cannot be completed, by our proof for a model of the machine, is the subject of [another result here](../donkey-kong-22-6/README.md).

The search programs are in [search](search/README.md).

A project by jfulfo and Claude. jfulfo chose the direction and the game, supplied their own copy of it and made the decisions. Claude, an AI model by Anthropic working as several agents, wrote the emulator and the search, and made the game, the tests and this text. The project is independent: Anthropic and the makers of Donkey Kong and MAME have nothing to do with it.
