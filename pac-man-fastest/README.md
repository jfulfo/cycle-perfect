# Arcade Pac-Man: a perfect game in 3:08:31, tool-assisted

**A tool-assisted perfect game of arcade Pac-Man, 3,333,360 points, takes 3 hours, 8 minutes and 31 seconds from the start button to the last dot. It is the fastest perfect game we know of.** The fastest one by a person that we know of is [David Race's 3:28:49](https://www.speedrun.com/pacman/runs/zgkd79vy) of 2013; ours takes 20 minutes and 18 seconds less. A person played that one. Ours was put together by a search program and played by an emulator, so it is no human record.

**Status: TESTED**, in stock MAME 0.289 only.

This is an ordinary perfect game: every dot, every energizer, every fruit, and all four ghosts for each energizer as long as they turn blue. It is played with one coin, and it does not use the bug that [our game with 3,379,260 points](../pac-man/README.md) uses. The program is the original of 1980 (MAME set `pacman`) at its normal speed, without a speed-up chip. The switches: one coin for one credit, five lives, a bonus life at 10,000 points, normal difficulty.

## The time

Counted as on speedrun.com, from the press of the start button to the last dot: 685,542 frames, at 60.606 frames a second.

| part | frames | time |
|---|---:|---:|
| from the start button until play begins | 254 | 0:04 |
| levels 1 to 20 | 73,950 | 20:20 |
| levels 21 to 255, 235 times the same board | 606,300 | 2:46:44 |
| level 256 | 5,038 | 1:23 |
| **together** | **685,542** | **3:08:31.4** |

No life is lost before level 256. There, five lives are given up on purpose: the right half of that screen is broken, and its nine dots come back with every life. A perfect game needs them all six times.

| level | last dot after | seconds | next board begins after | points |
|---|---:|---:|---:|---:|
| 1 | 4,083 | 67.4 | 4,434 | 14,800 |
| 2 | 3,581 | 59.1 | 4,572 | 15,200 |
| 3 | 3,394 | 56.0 | 3,750 | 15,600 |
| 4 | 3,391 | 56.0 | 3,744 | 15,600 |
| 5 | 3,404 | 56.2 | 4,266 | 16,000 |
| 6 | 3,350 | 55.3 | 3,702 | 16,000 |
| 7 and 8 | 3,355 | 55.4 | 3,708 | 16,600 |
| 9 | 3,329 | 54.9 | 4,206 | 18,600 |
| 10 | 3,309 | 54.6 | 3,660 | 18,600 |
| 11 | 3,339 | 55.1 | 3,690 | 20,600 |
| 12 | 3,401 | 56.1 | 3,756 | 20,600 |
| 13 | 3,401 | 56.1 | 4,278 | 24,600 |
| 14 | 3,367 | 55.6 | 3,720 | 24,600 |
| 15, 16 and 18 | 3,332 | 55.0 | 3,684 | 24,600 |
| 17 | 2,039 | 33.6 | 2,916 | 12,600 |
| 19 and 20 | 2,039 | 33.6 | 2,394 | 12,600 |
| 21 to 255 | 2,228 | 36.8 | 2,580 | 12,600 |

Frames are counted from the moment play begins on the level. The time until the next board includes the flashing maze and, after levels 2, 5, 9, 13 and 17, a short film. Level 256 brings 90 points with each of the first five lives and 6,310 with the last.

## What this is not

- **No human record and no leaderboard entry.** A program chose the joystick moves, frame by frame. We think that no person could play this game.
- **Not shown to be the shortest possible.** Several of the levels 1 to 16, and level 256, were still getting faster when we stopped the search. So a faster game can very probably be made.
- **Not tried on a real machine.** A real board makes the processor wait where MAME does not ([our model of the board](../pac-man-board/README.md)), so this recording would not work there as it is.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## Earlier work

We found no earlier complete tool-assisted perfect game with a time. Parts of one existed before ours, and nothing of their routes is used here:

- **Levels 1 to 21, tool-assisted**, 2023, by The Perfect Game of Pac-Man: [a video](https://www.youtube.com/watch?v=SJsvZPlOSXE) with a clock that runs from the start button to the last dot and ends at about 24:25. Our game is at that dot after 21:01, about 3 minutes and 24 seconds sooner.
- **One board of level 21**, made by a computer and named "Unpattern", by Todd ("qnz"), 2011, on the forum of classicarcadegaming.com: about 38 seconds. The posts do not say exactly what is counted.
- **[PacmanPatternFinder](https://github.com/RelentlessOldMan/PacmanPatternFinder)**, a search for the fastest perfect game, also made with Claude: level 21 in 2,316 frames. We played its inputs in our emulator and count the same; ours takes 2,228. It also describes a whole game in 3:25:23, but not a perfect one.

## How to watch

You need [MAME](https://www.mamedev.org) **0.289** and your own ROM set `pacman`. The game is not included; [here are the SHA-1 sums](../pac-man/README.md#how-to-watch) of its files. In this folder:

```sh
export MAME=/path/to/mame ROMS=/folder/that/holds/the/set
sh play.sh watch  NEWFOLDER           # in a window at normal speed, 3 h 9 min
sh play.sh watch  NEWFOLDER 74500     # the same, but as fast as the PC can until shortly before level 21; 681000: until level 256
sh play.sh report NEWFOLDER           # without a window, 2 minutes on our PC
```

`report` lists every level and ends with

```
last dot in frame 686363, score 3333360
coins 1; start button first pressed in input 821
lives lost before level 256: 0; on level 256: 5
from the start button to the last dot: 685542 frames, 3:08:31.4
```

On Windows run it in Git Bash and write the paths like `C:/games/mame.exe`. `NEWFOLDER` is any folder name that does not exist yet. The recording is a list of 686,363 inputs, two bytes for each frame from power-on; `check.lua` gives them to MAME's input ports and only reads the memory of the game. Tested on Windows 11; not tried on Linux or macOS.

## What was checked

| check | result |
|---|---|
| the whole game, by the agent that made it, in our emulator and in stock MAME | 3,333,360 points, last dot in frame 686,363 |
| the same in stock MAME, by the coordinating agent, with its own script | the same |
| the same with the files here, by the agent that wrote this page | the same, as printed above |
| every change of the score in the whole game | all explained by the rules: no wrong addition |
| control: the joystick left alone for 300 frames, about 5 seconds, on the way | the game is lost at 1,462,890 points, and the script says so |

## How it was made

A model of the game in C plays one board: Pac-Man, the ghosts, the dots, the fruit and the time in which the ghosts are blue. On 1,370,497 random frames of level 22 it did the same as our emulator of the machine. A beam search plays many games side by side with this model and keeps the most promising ones: those with the least time used so far plus an estimate of the way that is still needed. It was run many times with changed settings, and the best board of each level was kept. Finished boards were then improved: the search went back to a random moment in the board and looked for a faster way on from there. This gave most of the 67 seconds by which this game is faster than [our first one](../history.md#pac-man-a-fast-perfect-game).

From level 21 to level 255 the rules and speeds stay the same, and play begins in the same state but for the score, the level number and the clock. The clock only changes how long a fruit stays, and our board eats each fruit in time. So one board serves for 235 levels.

The search programs are not in this repository yet, because they are still being changed. The recording does not need them.

A project by jfulfo and Claude. jfulfo chose the direction and the game, supplied their own copy of it and made the decisions. Claude, an AI model by Anthropic working as several agents, wrote the emulator, the model and the search, and made the game, the tests and this text. The project is independent: Anthropic and the makers of Pac-Man and MAME have nothing to do with it.
