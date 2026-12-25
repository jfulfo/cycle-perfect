# Donkey Kong (arcade): 2,030,800 points on the first screen, tool-assisted

**A tool-assisted game of arcade Donkey Kong, US set 1 (MAME set `dkong`), scores 2,030,800 points without leaving the first screen.** It starts at power-on, on one coin, with inputs only; the program is not changed. The recording ends after two hours, at frame 438,154, because we stopped there. No life is lost.

**Status: TESTED**, in stock MAME 0.289. The best tool-assisted score that we knew of before is 2,010,900, by [Matthew Tecchio](https://www.youtube.com/watch?v=Uuv2kWmQ4CI). That is another kind of game: a complete one, through all levels up to 22. The idea of staying on the first screen, and the way to hold the barrels back, are [the work of others](#what-is-not-ours).

## What this is not

- **No human record, and not to be compared with one.** A program picked every input, frame by frame. The best human score that we know of is 1,272,800, by Robbie Lakeman in 2021. We say nothing about whether a person could do this.
- **No proof that it can go on without end.** This is as far as we ran it. We see no reason why it should stop: the time counters that we know of start again instead of running out, and the run has passed six of these restarts. But each stretch was found by a search and does not repeat exactly.
- **Not tried on a real board.** The timing there may differ a little from MAME, and then these inputs would soon stop working.
- No person has checked this result so far.

## How it works

The last barrel leaves at frame 4,329, 71 seconds after power-on. After that no barrel comes for 433,825 frames (1 hour 59 minutes), the bonus timer stands still at 2,500, and Jumpman jumps over two standing fires, for 300 points each time.

- **Donkey Kong can be made to wait.** On this screen the bonus timer counts down only when a barrel is released. Once it is at half or below, a barrel that is due is released only if a counter in memory (`6019`) is odd at the moment when the game looks. That counter runs in the time that the program has left over in each frame, and this depends a little on what the player does. Our program chose the inputs so that the counter was even all 63,624 times the game looked after the last barrel.
- **Two fires stand still.** From difficulty 3 on, two of the fires may enter a mode in which they stop for a while. Whether they stay is again decided by a random byte that depends on the inputs. Both stand on one spot on the bottom floor.
- **The two other fires are out of the way**, on the top floor. By the code of the program, fires that high take no ladder down.
- **The difficulty does not grow for ever.** Its counter has 8 bits. After 65,536 frames (18 minutes) it starts again, and the difficulty falls from 5 to 1. This happens six times in the recording.

The game shows six digits. They start again at 0 at frames 218,217 and 431,588, so the last screen shows **030800**. 2,030,800 is the number of points really awarded.

| points awarded | frame | time from power-on | digits on the screen |
|---:|---:|---|---|
| 500,000 | 111,588 | 0:30:41 | 500200 |
| 1,000,000 | 218,217 | 1:00:00 | 000000 |
| 1,500,000 | 324,902 | 1:29:20 | 500100 |
| 2,000,000 | 431,588 | 1:58:41 | 000200 |
| 2,030,800 | 438,154, the end | 2:00:29 | 030800 |

## How to replay it

You need [MAME](https://www.mamedev.org) **0.289** and your own ROM set `dkong` (US set 1). The game is not included. In this folder, on Windows in Git Bash:

```sh
export MAME=/path/to/mame ROMS=/folder/with/dkong.zip
sh mame/run.sh movies/score_2m.in NEWFOLDER            # no window; prints what happens and the points
python3 tools/addup.py NEWFOLDER/awards.txt            # adds up all awards
```

Or MAME's own recording of the same game, in a window and without any script. It takes two hours at normal speed; with `-nothrottle` it runs as fast as the PC can.

```sh
mame dkong -noreadconfig -rompath /folder/with/roms -input_directory movies -playback score_2m.inp -skip_gameinfo
```

MAME writes a folder `cfg` into the current folder.

**The control.** `DKX=400000 DKN=405000 sh mame/run.sh movies/score_2m.in NEWFOLDER` leaves the stick and the button alone from frame 400,000 on. A barrel comes at frame 400,008. The same was done at two earlier places, with a shorter recording that has the same first 44,938 frames: left alone from frame 20,000 on, a barrel comes at 20,007, and from frame 30,000 on at 30,024. So it is the player's input that holds the barrels back.

## What was checked

| check | result |
|---|---|
| the whole game in stock MAME 0.289, inputs through its input ports, by the agent that made it; the script only reads | 2,030,800 points at frame 438,154, 4 lives, still on the first screen |
| the same by the coordinating agent, with a separate script | the same |
| MAME's log of all 6,784 awards ([movies/score_2m_awards.txt](movies/score_2m_awards.txt)): 37 of 100, 6,732 of 300 and 15 of 500 points, added up as whole numbers | 2,030,800; before every award the sum agrees with the score in memory |
| our own emulator against MAME, over the whole game | the same hash of work memory and screen memory at every interrupt |
| MAME's own recording of the game ([movies/score_2m.inp](movies/score_2m.inp)), played back to its end without a window and with a script that only reads memory (`mame/playback.sh`), by the agent that made it | the same points, lives and frame, and the same hash as the replay from the plain inputs |
| this recording in a window | not watched |

## What is new, as far as we found

By our searches of 24 December 2026: the demonstration in the unchanged game, from power-on, at full difficulty, and past the points where the difficulty starts again. One topic of the Donkey Kong Forum is known to us only from extracts in search results.

## What is not ours

- **The idea** of points without end on the first screen: Kosmic, [DK 1-1 TAS demo](https://www.youtube.com/watch?v=06UrBQ3TO1I) of 19 February 2025, an attempt that failed, and [Beyond the Donkey Kong Kill Screen](https://www.youtube.com/watch?v=kMiKd9Dzvow), where it was done in an edited game and the attempt in the real one was stopped by the rising difficulty. The same idea was posted on donkeykongforum.net, topic 688, known to us only from extracts in search results.
- **The way to hold barrels back**: public since 31 January 2025, [pastebin.com/WXR5iy7t](https://pastebin.com/WXR5iy7t).
- **The best earlier tool-assisted score that we know**: 2,010,900, by Matthew Tecchio, 27 October 2026.

The rivet screen of level 22, which cannot be completed, by our proof for a model of the machine, is the subject of [another result here](../donkey-kong-22-6/README.md).

A project by jfulfo and Claude. jfulfo chose the direction and the game, supplied their own copy of it and made the decisions. Claude, an AI model by Anthropic working as several agents, wrote the emulator and the search, and made the game, the tests and this text. The project is independent: Anthropic and the makers of Donkey Kong and MAME have nothing to do with it.
