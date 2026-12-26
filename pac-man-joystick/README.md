# Arcade Pac-Man: 3,337,380 points, with a level 9 that a person could play

**A tool-assisted game of arcade Pac-Man, the original 1980 program (MAME set `pacman`), scores 3,337,380 points with 3 lives, beating the record score of 3,333,360 by 4,020.** One coin goes in before the game; then come the start button and the joystick, nothing else.

It uses the same bug as [our best game, 3,379,260 points](../pac-man/README.md): the program adds 9,800 points too many when Pac-Man eats an energizer and a ghost in just the right moment. That game is played with one coin and the joystick too, but we think that no person could play it: an earlier one of its kind, which we measured, needs 1,748 pushes in one exact frame each before the bug comes. New here is the route. It has 84 pushes, and **only one of them is exact to a single frame.** One of the others has 9 frames of time, all the rest have 13 or more.

No person has done it yet. This folder has the route, the recording, and [a practice kit](#practise-it) that starts you a few seconds before the exact push.

![The end of the route. Push 81, down, is exact to one frame: Pac-Man stands at the wall by the upper right corner of the ghosts' house, and the orange ghost is on the spot where Pac-Man starts the level. Then right, down, and right again just before the energizer in the lower right corner](route-end.svg)

**Status: TESTED**, in stock MAME 0.289.

## The route on level 9

[**All 84 pushes, with a picture of the whole path**](ROUTE.md)

1. **Before level 9:** a perfect game, 126,400 points.
2. **The first 47 seconds:** 80 pushes. At the first energizer eat only one ghost. After push 43 take the first fruit, 2,000 points, at the last moment.
3. **Push 81, down: the exact one.** Pac-Man runs up into a wall and stands there for about 8 frames. Push when the orange ghost is on the spot where Pac-Man starts the level, the orange mark in the picture.
4. **Push 84, right:** 1 to 14 frames before the second energizer. Hold it until the ghost is eaten.

The score before the energizer is 129,960. The right sum would be 130,210. With the wrong addition it is **140,010**.

## How likely it is

With all 84 pushes in their windows, the wrong addition came in **699 of 4,200** simulated plays of the level, 16.6%. The rest is luck: differences in time that nobody can see. In about three of ten plays the first fruit is gone just before Pac-Man gets there, and then the same moment costs 200 points instead.

For a person we **estimate** 1 in 30 to 1 in 60 for each game. This takes the exact push to work once in 5 to 10 times. It leaves out ordinary mistakes on the way, and that the rest of the game has to be almost perfect too. One game gives one try, about 13 minutes after the start.

## The score

| | |
|---|---:|
| the best possible game with 3 lives, every addition right | 3,333,180 |
| given up on level 9: three ghosts at each of the first two energizers | - 5,600 |
| **awarded**, and the score of the control | **3,327,580** |
| the wrong addition | + 9,800 |
| **score** | **3,337,380** |

The record score of 3,333,360 needs the setting with five lives, which makes six with the bonus life: on the broken level 256 every life brings 90 more points. Our game has the factory setting with three lives, and so four on that level.

**The control** is the same game with the coin and the start button one frame later. The joystick does exactly the same, the addition on level 9 comes out right, and the game ends with 3,327,580 points.

**Another machine has a higher maximum:** [3,338,420 points, reported for Billy Mitchell in November 2020](https://www.youtube.com/watch?v=mgonRaE9oJM) on a Reunion machine. That machine runs [another program, with one more hidden dot and a second key](https://perfectpacman.com/2023/07/14/another-perfect-score-that-wasnt/), and 3,338,420 is its perfect score. All scores here are for the original 1980 program.

## Practise it

You need [MAME](https://www.mamedev.org) **0.289** and your own ROM set `pacman`; [here are the SHA-1 sums](../pac-man/README.md#how-to-watch) of its files. The game is not included.

On Windows open [`practice/practice.bat`](practice) in an editor, change the two lines that say where MAME and `pacman.zip` are, and start it. In a shell:

```sh
export MAME=/path/to/mame ROMS=/folder/that/holds/the/set
sh practice/practice.sh 2
```

| | what you do |
|---|---|
| 1 | watch the machine play the level. The wrong addition always comes |
| **2** | **the exact push and the last push; the machine does the rest. Starts 3.5 seconds before the exact push** |
| 3 | the same, from the start of the level |
| 4 | everything in the last 10 seconds |
| 5 | the whole level |

After every try the window says how many frames you were too early or too late and what the score did. The next try starts by itself. A countdown leads to the exact push; it can be turned off.

The first start takes half a minute to a minute longer: MAME plays our recordings up to level 9 as fast as it can and saves its own starting points on your PC. The scripts only read the memory of the game. More in [READ_ME.txt](practice/READ_ME.txt).

## Watch or check the recording

```sh
sh play.sh watch NEWFOLDER            # in a window; fast until shortly before level 9, then at normal speed
sh play.sh short NEWFOLDER            # the game and its control up to the second energizer of level 9, no window: about 12 seconds on our PC
sh play.sh whole NEWFOLDER            # both whole games, no window: 4 minutes
```

`short` and `whole` compare the scores with the ones here and print `OK` or `FAILED`. `NEWFOLDER` is a folder that does not exist yet. On Windows use Git Bash and paths like `C:/...`. At the end of the whole game the screen shows 337,380, because the game counts only six digits.

## What was checked

| check | result |
|---|---|
| the whole game in stock MAME 0.289, by the agent that made it, and by the agent that wrote this page with `play.sh whole` | 3,337,380; one wrong addition, on level 9; every other change of the score follows the rules |
| the control, the same way | 3,327,580; no wrong addition |
| the inputs of both | one coin, one press of the start button, and from input 828 on (829 in the control) only the joystick |
| 4,200 plays of level 9 with every push at a random moment in its window, in our emulator | 9,800 points too many in 699. Repeated with other random numbers: 703 of 4,000 |
| the practice kit, mode 2, with pushes made by a script; 70 tries each | exact push exact: 16 wrong additions. One frame too early or too late: none in either. Two frames: Pac-Man misses the moment every time |
| mode 2 without any push | "a miss", as it should be |
| one input changed in the recording: push 81 comes one frame later | the sum is right, 130,210, and `play.sh` prints `FAILED` |

## Limits

- **In an emulator only.** The bug depends on exact timing, and a real board makes the processor wait where MAME does not. It has not been seen on a real machine. [What our model of the board says about it](../pac-man-board/README.md).
- **The levels around level 9 are machine play** in our recording. Only the route on level 9 follows rules that a person can keep: turns held early, no turning back in a corridor except in the pause after an eaten ghost, and one wait at a wall, before push 81.
- No human record and no leaderboard entry, and not the highest possible score.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## How it was made

A search program played level 9 with only such pushes and looked for a moment in which an energizer, a ghost and enough work for the processor come together. The work comes from the ghosts: how far each of them moves in that frame. Finds were played back in our own emulator with many times for the coin, then in MAME. The programs are in [search](search/README.md).

A project by jfulfo and Claude. jfulfo chose the direction and the game, supplied their own copy of it and made the decisions. Claude, an AI model by Anthropic working as several agents, found the bug, wrote the emulator and the search, and made the game, the kit and this text. The project is independent: Anthropic and the makers of Pac-Man and MAME have nothing to do with it.
