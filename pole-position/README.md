# Pole Position (arcade): 68,612.28 points, tool-assisted, one game

**A tool-assisted game of arcade Pole Position, Atari version 2 (MAME set `poleposa2`), scores 68,612.28 points.** 144 cars are passed, 37 seconds are left, and the race takes 207"99 on the clock of the game.

**MAME's own screen shows 68840. That number is too high, and we do not claim it.** MAME 0.289 adds some decimal numbers wrongly. We count the correct sum of all awards; [see below](#why-mame-shows-another-number). The fault was found and corrected by [tpaxia](https://github.com/mamedev/mame/pull/15866), not by us.

**Status: TESTED**, in stock MAME 0.289.

| | points |
|---|---:|
| distance, in 10,436 small awards (qualifying lap 10,007.08, race 40,005.20) | 50,012.28 |
| pole position | 4,000 |
| 144 cars passed, 50 each | 7,200 |
| 37 seconds left, 200 each | 7,400 |
| **correct sum** | **68,612.28** |
| what MAME 0.289 adds up | 68,848.60 (the screen cuts this to tens) |

![The last screen in MAME, with 68840 points and a race time of 207"99](end-screen.png)

## Compared with others

| game | points | how |
|---|---:|---|
| this one | 68,612.28 | tool-assisted, correct sum |
| Prog61, 2019, [\[TAS\] Pole Position arcade (67500)](https://www.youtube.com/watch?v=MmVUi23AGcE) | 67,500 on the screen of MAME | tool-assisted. Its title and description give 140 cars and 30 seconds left. By our own calculation that is a correct sum of about 67,000; we did not measure it |
| reported for 1 July 1984 | 67,310 | by hand; we know of no photo or film |
| filmed on an original board | 67,260 | by hand |

The scores by hand are as we read them in forum posts. The game settings here are those given there for 67,310: game time 120 seconds, 4 laps, practice rank C, extended rank G.

## What this is not

- **No human score and no leaderboard entry.** A program picked every input. In places the lever flicks to the low gear for one tick about every third tick, which a person can hardly do.
- **Not shown to be the highest possible.** It is the best game that our search had found.
- **Not tried on a real board.**
- **This version of the program only.** `poleposa2` is Atari's version. We compared the versions a little: the same driving meets other traffic in Atari version 1, in the World version and in the Japanese one. So these inputs do not fit them, and their scores may be different.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## Why MAME shows another number

The game keeps its score in decimal digits. After each addition the processor, a Z8002, corrects the digits with an instruction named DAB. MAME 0.289 does this wrongly for 1,320 of the 20,000 possible additions of two digits, and the score grows too fast. In this game that makes 236.32 points.

- **The race is not affected.** In our own emulator of the two processors we ran a whole game with correct and with faulty adding. Clock, car, traffic and random numbers were the same.
- **What is correct?** The rule in Zilog's manual. It agrees with all of tpaxia's published measurements of a real Z8001. The boards of the game have a Z8002, which should behave the same; we did not test one.
- **Newer versions of MAME may show a third number.** The correction of August 2026 in MAME's source still gets 336 of the 20,000 additions wrong, by our calculation, and then the score comes out too low. We read that rule and did not run that version. tpaxia corrected it again in October 2026 in [z8000_emu](https://github.com/tpaxia/z8000_emu); that rule agrees with ours.

## How to replay it

You need [MAME](https://www.mamedev.org) **0.289** and your own ROM set `poleposa2`. The game is not included. In this folder:

```sh
bash run.sh /path/to/mame /folder/with/roms                                           # in a window, about 4 minutes
bash run.sh /path/to/mame /folder/with/roms -video none -sound none -nothrottle       # no window, about 20 seconds
run.bat C:\path\mame.exe C:\folder\with\roms                                         # Windows without Git Bash
```

At the end it prints the correct sum, MAME's own total and the comparison with our model, as in [result.txt](result.txt), and saves the last screen as `end.png` in a new folder.

- `controls.txt` has the wheel, the gas, the brake, the lever and the coin for every frame. `play.lua` gives them to MAME's own controls and changes nothing else.
- `play.lua` tells the awards apart by size, and works out each small one for the distance with the formula of the game.
- `model.txt` has the place, the wheel angle and the speed that our own model predicts for every tick of the qualifying lap and the race.
- The script starts MAME for 20 seconds first. With an empty battery memory the machine starts differently.
- MAME's setting for the lever is "switch", not "toggle" (`cfg/poleposa2.cfg`).

## What was checked

| check | result |
|---|---|
| replay from nothing, by the agent that made the game | 68,612.28; all 11,001 ticks as in `model.txt` |
| the same with the files here, by the agent that wrote this page, without a window | the same, and the same picture of the last screen |
| a separate script by the coordinating agent, in stock MAME, which counts the awards by itself | 50,012.28 points for the distance, 144 awards for cars and 37 for seconds; the total on the machine is 68,848.60 |
| our own emulator, once with correct adding and once with MAME's | 68,612.28 and 68,848.60 |

## How it was made

Our emulator of the two Z8002 programs was compared with MAME tick by tick. From it we made exact models of the car and of the traffic. A search over wheel, pedals and lever then looked for the fastest race that still passes many cars. The emulator and the search are in [search](search/README.md); the search does not compile without our models of the car and of the traffic, which follow the game's program too closely to be published.

## What is not ours

- **The adding fault**: found, measured and corrected by [tpaxia](https://github.com/tpaxia/z8000_test).
- **The first tool-assisted game that we know of**: Prog61, 2019. We found it only after we had begun; see [history.md](../history.md).
- That MAME gives too many points in this game was noticed by players before; we know their posts only from extracts in search results.

A project by jfulfo and Claude. jfulfo chose the direction and the game, supplied their own copy of it and made the decisions. Claude, an AI model by Anthropic working as several agents, wrote the emulator and the search, and made the game, the tests and this text. The project is independent: Anthropic and the makers of Pole Position and MAME have nothing to do with it.
