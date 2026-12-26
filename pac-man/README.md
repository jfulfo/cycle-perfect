# Pac-Man (arcade, the original program of 1980, MAME set `pacman`)

**A tool-assisted game of arcade Pac-Man, the original 1980 program (MAME set `pacman`), scores 3,379,260 on one coin, beating the record score of 3,333,360 by 45,900.** It uses a bug in the game's adding of points, which nine times, on levels 9, 12 and 13 once each and on levels 14, 16 and 18 twice each, gives 9,800 points too many. The coin goes in 12 seconds after power-on; after that only the joystick is used. It was
played in stock MAME 0.289 only. **The claim is for this emulator:** the bug depends on exact timing, and a real board makes the processor wait where MAME does not, so this list of moves would not work there as it is. [For our model of the real board there is another game with the bug](../pac-man-board/README.md). A program made the game, so it is no human record and no leaderboard record. The bug, the games and the texts are the work of AI agents (Claude).

The first version of this page, on 24 December 2026, had 3,337,960 with one wrong addition; later ones had 3,350,560 and 3,355,660 with five, and 3,368,860 with seven. [All of these games are still here](#earlier-games-3368860-3355660-and-3350560).

![The nine wrong additions, on levels 9, 12 and 13 once each and on levels 14, 16 and 18 twice each: each time Pac-Man eats an energizer and a ghost, and the score goes up by 10,050 instead of 250](score-jump.gif)

**A level that a person could play:** [another tool-assisted game, 3,337,380 points](../pac-man-joystick/README.md), gets the wrong addition on a route with only one push that is exact to one frame. There is a practice kit for it.

Another tool-assisted game on one coin scores 3,335,360. It also has only one wrong addition, but that comes after 12 minutes, so it is the one to watch. [The paper](paper.pdf) explains the error step by step.

## See it yourself in 12 minutes

You need [MAME](https://www.mamedev.org) **0.289** and your own ROM set `pacman`; the game is not included. In this folder:

```sh
export MAME=/path/to/mame ROMS=/folder/that/holds/the/set     # the folder with pacman.zip; on Windows use Git Bash and paths like C:/...
sh recordings/play.sh watch short NEWFOLDER
```

A window opens and the game with 3,335,360 points plays by itself. After 11 min 54 s, on level 8, Pac-Man eats the second energizer of the level at **109,950** points. He gets 50 points for it and 200 for the ghost that follows him, so the score should be 110,200. It jumps to **120,000**. Then close the window.
In the game with 3,379,260 points the same happens nine times, the first time after 13 min 25 s. [More commands](#how-to-watch) play the whole games and their controls.

## How exact it is

With the same joystick moves we tried 43 times for the coin: the one in the movie and 42 around it. In the game with 3,379,260 points, from 21 frames earlier to 21 later, only the time in the movie gives all nine gains; 1 other gives two of them, 10 give one and 31 give none. In the games below they go from 18 frames earlier to 24 later. In the game with 3,337,960 points 13 of them give the one gain, in the game with 3,335,360 points 11; the others give the right sum.

**When the same fault comes at another score, it costs points:** unless the score is just below a multiple of 10,000, the ghost's 200 points are lost and nothing is gained.

**We think that no person can play the movies in this folder.** For the game with 3,335,360 points we measured it. Up to the wrong addition it needs 2,186 pushes of the joystick, and 1,748 of them have to come in one exact frame. With only the pushes of level 8 shifted at random by up to one frame, no try gave the wrong addition: 0 of 822. Even with every push
of level 8 inside its own window, so that the path stays the same, it came in only 118 of 164 tries. For the other games on one coin the joystick was not measured; they were made in the same way. A route that a person could play was found later, for level 9; [it has its own folder](../pac-man-joystick/README.md). All these tests were made in our own emulator, without wait states, not in MAME.

## The scores

Status: **TESTED**. All games here run on the original 1980 program, MAME set `pacman`. MAME also lists a changed program of 1981, `pacmod`, "Pac-Man (Midway, harder)", and an original Midway board may have that one; we have not tried it there. We found no earlier report of this bug (searches of 24 and 26 December 2026).

| category | score | coins before the game | coins during play | switches | |
|---|---|---|---|---|---|
| **one coin** | **3,379,260** | 1, after 12 seconds | 0 | 5 lives, bonus life at 10,000 | nine wrong additions |
| one coin | 3,368,860 | 1, after 12 seconds | 0 | the same | seven wrong additions |
| one coin | 3,355,660 | 1, after 12 seconds | 0 | the same | five wrong additions |
| one coin | 3,350,560 | 1, after 12 seconds | 0 | the same | five wrong additions |
| one coin | 3,337,960 | 1, after 12 seconds | 0 | the same | one wrong addition, on level 16 |
| one coin | 3,335,360 | 1, after 12 seconds | 0 | the same | one wrong addition, on level 8 |
| one coin, every point added correctly | 3,333,360 | 1 | 0 | the same | the "perfect" score, reached before us by others |
| coins during play | 3,350,500 | 1 | 5 | 5 lives, bonus life at 20,000 | four wrong additions |
| | 3,340,670 | 1 | 2 | the same | one wrong addition |
| | 3,349,790 | 1 | 4 | the same | three wrong additions; not in this folder |

**Limits, for all of these games:**

- **A computer made them.** [Search programs](search/README.md) found the presses. Nobody played them.
- **The timing is that of MAME 0.289.** The error needs an interrupt between two particular instructions. A real board makes the processor wait where MAME does not, so these recordings would not work there as they are.
  The only published measurement on Puck Man boards that we found ([zzzaccaria.com](http://www.zzzaccaria.com/arcade/ArduinoMegaICT.htm)) reports that reads of the RAM meet the WAIT signal and that writes and ROM reads do not, but it gives its widths without a unit, so it does not settle the exact timing. In [our model of the board](../pac-man-board/README.md), which has the waits of Midway's circuit diagram, the game with 3,379,260 points goes wrong on level 1. Another game on one coin, made for that timing, gets the wrong addition on level 9 there and scores 3,337,680. That is a model.
  **No original board was tried.**
- **None of the scores is shown to be the highest possible.**
- The game counts only six digits. The score starts again at 0 three times, so the last screen of the game with 3,379,260 points shows **379,260**.
- All games start at power-on and use coins, start button and joystick only: no change of memory, and no service switch. The one for skipping levels (rack advance) was not used.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## 1. One coin: 3,379,260

The coin goes in at input frame 700, 12 seconds after power-on. After that only the start button, once, and the joystick are used. Nine times Pac-Man eats an energizer and the ghost behind him in the next frame. On levels 14, 16 and 18 this happens twice, at the second energizer and at the last; between them he eats all four ghosts at the third.

| level | energizer | after power-on | the score goes from | to | it should be |
|---|---|---|---:|---:|---:|
| 9 | second | 13 min 25 s | 129,910 | **139,960** | 130,160 |
| 12 | second | 18 min 54 s | 189,910 | **199,960** | 190,160 |
| 13 | second | 21 min 49 s | 219,930 | **229,980** | 220,180 |
| 14 | second | 23 min 22 s | 239,830 | **249,880** | 240,080 |
| 14 | fourth | 24 min 2 s | 259,870 | **269,920** | 260,120 |
| 16 | second | 27 min 41 s | 299,910 | **309,960** | 300,160 |
| 16 | fourth | 28 min 24 s | 319,820 | **329,870** | 320,070 |
| 18 | second | 31 min 17 s | 349,910 | **359,960** | 350,160 |
| 18 | fourth | 32 min 0 s | 369,820 | **379,870** | 370,070 |

In eight of the nine the 50 points do not carry, and the game writes an old middle pair of digits back over the right one. In MAME this can be seen in the score at the end of each frame: 129,910, then 129,960, then 139,960 on level 9.
At the fourth energizer of level 14 the 50 points do carry. There the frame ends with a half-finished sum, 259,820, and the next one with 269,920. The single bytes were read in our own emulator: the game writes back 99 five times, on levels 9, 12 and 13 and at the second energizers of 16 and 18; 98 three times, at the second energizer of 14 and the fourth of 16 and 18; and at the fourth of 14 its own 99 over a 00.

| | |
|---|---:|
| a perfect game | 3,333,360 |
| left behind on level 2: the second fruit | - 300 |
| left behind on levels 9, 12, 13, 14, 16 and 18, at the first energizer: two ghosts on each | - 14,400 |
| left behind on levels 12, 13 and 15, at other energizers, so that the score fits later | - 8,000 |
| left behind on levels 9 and 13, after the wrong addition: three ghosts on each | - 5,600 |
| left behind on levels 12, 14, 16 and 18, after the wrong addition at the second energizer: the last ghost on each | - 6,400 |
| left behind on levels 14 and 18, after the wrong addition at the fourth energizer: two ghosts on each | - 4,800 |
| left behind on level 16, after the wrong addition at the fourth energizer: three ghosts | - 2,800 |
| **awarded** | **3,291,060** |
| nine errors | + 88,200 |
| **score** | **3,379,260** |

**The controls.** Nine more games have the same coin and the same length. Only a few joystick inputs around the events are different, so that the wrong additions disappear one after the other, the last one first. The scores go down in steps of exactly 9,800:

| of 1,057,375 inputs | wrong additions on levels | score |
|---|---|---:|
| this game | 9, 12, 13, 14 twice, 16 twice, 18 twice | 3,379,260 |
| 1 joystick input changed | 9, 12, 13, 14 twice, 16 twice, 18 once | 3,369,460 |
| 6 joystick inputs changed | 9, 12, 13, 14 twice, 16 twice | 3,359,660 |
| 7 joystick inputs changed | 9, 12, 13, 14 twice, 16 once | 3,349,860 |
| 12 joystick inputs changed | 9, 12, 13, 14 twice | 3,340,060 |
| 17 joystick inputs changed | 9, 12, 13, 14 once | 3,330,260 |
| 18 joystick inputs changed | 9, 12, 13 | 3,320,460 |
| 23 joystick inputs changed | 9, 12 | 3,310,660 |
| 28 joystick inputs changed | 9 | 3,300,860 |
| 33 joystick inputs changed | none | 3,291,060 |

The game and all nine controls have been played to the end in MAME.

As in the other games, no life is lost before level 256. The game ends 4 h 50 min after power-on.
Files: `recordings/pacman-one-coin-3379260.inputs.gz`; the controls are called `pacman-one-coin-control-` and their score.

### Earlier games: 3,368,860, 3,355,660 and 3,350,560

These were the best games in earlier versions of this page, on 25 December 2026. All are on one coin. Their files are in `recordings/` too, with the score in the name.

| | wrong additions on levels | left behind | its controls end with |
|---|---|---:|---|
| **3,368,860** | 9, 12, 13, 16 twice, 18 twice | 33,100 | 3,359,060, 3,349,260, 3,339,460, 3,329,660, 3,319,860, 3,310,060, 3,300,260 |
| **3,355,660** | 9, 12, 13, 15, 18 | 26,700 | 3,345,860, 3,336,060, 3,326,260, 3,316,460, 3,306,660 |
| **3,350,560** | 9, 12, 15, 16, 18 | 31,800 | 3,340,760, 3,330,960, 3,321,160, 3,311,360, 3,301,560 |

### One coin, one wrong addition: 3,337,960

| | |
|---|---|
| the coin | input frame 720, 12 seconds after power-on |
| after that | the start button once, then only the joystick |
| the wrong addition | level 16, 24 min 45 s after power-on, at the second energizer: from 279,990 to **290,040**. Right would be 280,240 |
| lives | none is lost before level 256. There all are used up, as in a perfect game, for the dots that come back with each life |
| end | 4 h 48 min after power-on |

**The control.** The same play with the coin 24 frames later has no wrong addition and ends with 3,328,160 points. The difference is exactly 9,800, and it appears on level 16.

| | |
|---|---|
| a perfect game | 3,333,360 |
| left behind on level 16, so that the score fits: two ghosts at the first energizer | - 2,400 |
| left behind on level 16: three ghosts after the wrong addition | - 2,800 |
| **awarded** | **3,328,160** |
| the error | + 9,800 |
| **score** | **3,337,960** |

Files: `recordings/pacman-one-coin-3337960.inputs.gz`, a recording of it by MAME itself (`pacman-one-coin-3337960.inp`, SHA-1 `ace9473bd8384586ace8366b1afad1d094a4cf17`), and the control (`pacman-one-coin-control-3328160`).

### One coin, one wrong addition after 12 minutes: 3,335,360

In this game the bug can be seen soonest. The coin goes in at input frame 732, 12 seconds after power-on. The wrong addition comes on level 8, 11 min 54 s after power-on, at the second energizer: from 109,950 to **120,000**. Right would be 110,200. The control, with the coin 18 frames later, ends with 3,325,560 points and has no wrong addition.
Left behind are the last ghost at one energizer of level 1 (1,600), and on level 8 two ghosts at the first energizer (2,400), the first fruit (1,000) and three ghosts after the wrong addition (2,800): 3,333,360 - 7,800 + 9,800 = 3,335,360.

Files: `recordings/pacman-one-coin-3335360.inputs.gz`, the same up to the wrong addition (`pacman-one-coin-short`), and the control (`pacman-one-coin-control-3325560`).

### Why the time of the coin matters

The interrupt that comes with every frame also keeps a clock of hours, minutes and seconds from power-on. The more digits change, the longer this takes: 276 processor cycles for an ordinary tenth of a second, 362 for a full second. The time of the coin decides which step falls into the frame of the energizer.
In the two games with one wrong addition the ghosts stand so that an ordinary tenth of a second is enough. In the game with 3,379,260 points such a step falls into the frame of the energizer eight of the nine times, and not at the fourth energizer of level 14.

## 2. One coin, every addition correct: 3,333,360

A complete game with the known perfect score, coin 10 seconds after power-on: `recordings/pacman-one-coin-perfect-3333360.inputs.gz`. People reached this score long before us. It is here as a comparison.

## 3. An older category: coins during play, 3,350,500

These games were made before the ones on one coin, and the best of them has fewer points than the best game on one coin now. Here coins are put in while the game is being played, which has nothing to do with playing the maze. A coin gives the program a little extra work, and that moves its addition to the moment at which it goes wrong. The error then happens four times:

| level | time | the score goes from | to | it should be |
|---|---|---|---|---|
| 8 | 11 min 28 s | 109,970 | **119,970** | 110,170 |
| 12 | 18 min 44 s | 189,970 | **199,970** | 190,170 |
| 13 | 20 min 32 s | 219,970 | **229,970** | 220,170 |
| 15 | 24 min 30 s | 269,970 | **279,970** | 270,170 |

Also in this folder: a simpler game with 3,340,670 points and one such error, on level 15 (259,870 to 269,870 instead of 260,070), and two short games that stop on level 5. One goes from 19,970 to **29,970**, the other loses 10,000 and goes to **10,170**; both should be at 20,170.

**Where the points come from**

| | the game with four errors | the game with 3,340,670 |
|---|---|---|
| a perfect game | 3,333,360 | 3,333,360 |
| left behind: one fruit each on levels 6 and 7 | - 1,700 | |
| left behind: ghosts on levels 11 and 14, so that the score fits | - 11,200 | |
| ghosts that cannot be eaten any more after an error, on the levels where it happens | - 8,800 | - 2,400 |
| nine dots on level 256 for each life lost | - 360 | - 90 |
| **awarded** | **3,311,300** | **3,330,870** |
| the errors, 9,800 each | + 39,200 | + 9,800 |
| **score** | **3,350,500** | **3,340,670** |

We computed this level by level from the list of score changes. A game in between, with three errors, has 3,349,790 points; it is not included.

## What goes wrong

The score of player 1 is kept in three bytes, two decimal digits in each: `4E80` (tens and ones), `4E81` (thousands and hundreds), `4E82` (above). One routine, at `2A5A`, adds points to it, one byte after the other. It is
reached in two ways:

- for dots, energizers and fruit from the **main loop**, which works through a list of tasks;
- for a ghost directly from the **interrupt** that comes once per frame (the call at `1780`).

Nothing stops the interrupt from coming while the main loop is in the middle of its own addition. Then the ghost's points are added to a half-finished score, and afterwards the main loop writes
back a byte that it had worked out before.

In the two short games with coins during play Pac-Man eats an energizer (50 points) at 19,920, and a ghost (200 points) in the next interrupt.

| | `4E82` | `4E81` | `4E80` | score |
|---|---|---|---|---|
| before | 01 | 99 | 20 | 19,920 |
| main loop has added 50 to the lowest byte | 01 | 99 | 70 | 19,970 |
| **gain:** it has worked out the middle byte, 99, but not yet written it (`2A70`). The interrupt adds 200 | 02 | 01 | 70 | 20,170, correct |
| the main loop goes on and writes 99 | 02 | **99** | 70 | **29,970** |
| **loss:** it has also written the middle byte and worked out the upper one, 01, but not yet written it (`2A77`). The interrupt adds 200 | 02 | 01 | 70 | 20,170, correct |
| the main loop goes on and writes 01 | **01** | 01 | 70 | **10,170** |

This is the case in which the lowest byte gives no carry. In the games on one coin it often does. On level 16 of the game with 3,337,960 points, 27 99 90 plus 50 is 27 99 40 with 1 to carry, so the main loop works out 00 for the middle byte with again 1 to carry. The interrupt adds 200 to the half-finished 27 99 40 and leaves 28 01 40. Then the main loop writes its 00 and adds its 1 to the 28: 29 00 40.
The step over 280,000 is counted twice.

In both cases the gain is 10,000 for the carry minus the 200 that are overwritten. It needs 98 or 99 in the middle byte. In the games with coins during play the other gains have 99 there too, except the one at 259,820,
which has 98: 25 98 70 becomes 26 00 70 in the interrupt and 26 **98** 70 after it. With any other value there, the same moment just loses the ghost's 200 points. In the loss the high score
on the screen shows the correct 20,170, since it was updated inside the interrupt.

**How the moment is hit.** The interrupt has to come right before the instruction at `2A6F` or `2A70` for the gain, and at `2A76` or `2A77` for the loss: a few processor cycles out of 50,688 in a frame. When the main loop
gets to its addition depends on how much other work there is. In the games on one coin the positions of the ghosts give it, often together with a step of the clock, and the time of the coin decides in which frame which step falls. In the other games a coin put in during play does. The searches tried starting times, coin times and
joystick moves until everything fitted.

## How to watch

You need **MAME 0.289** and your own ROM set `pacman`. The game is not included.

```sh
export MAME=/path/to/mame ROMS=/folder/that/holds/the/set
sh recordings/play.sh watch  short   NEWFOLDER    # the game with 3,335,360 points up to its wrong addition, 11 min 54 s, in a window at normal speed
sh recordings/play.sh report short   NEWFOLDER    # the same without a window; lists all changes of the score and those that the rules do not explain
sh recordings/play.sh watch  best    NEWFOLDER    # the whole game with 3,379,260 points, 4 h 50 min; nine wrong additions, the first after 13 min 25 s
sh recordings/play.sh report best    NEWFOLDER    # the same without a window
sh recordings/play.sh report best0   NEWFOLDER    # its control without a wrong addition: 3,291,060; best8 to best1 are the others
sh recordings/play.sh report seven   NEWFOLDER    # an earlier game: 3,368,860; its controls are seven6 to seven0
sh recordings/play.sh report five    NEWFOLDER    # an earlier game: 3,355,660; its controls are five4 to five0
sh recordings/play.sh report former  NEWFOLDER    # a still earlier one: 3,350,560; its controls are former4 to former0
sh recordings/play.sh watch  onecoin NEWFOLDER    # the whole game with 3,337,960 points, 4 h 48 min; its wrong addition comes after 24 min 45 s
sh recordings/play.sh report onecoin NEWFOLDER    # the same without a window
sh recordings/play.sh fast   onecoin NEWFOLDER    # MAME's own recording of it, no window and no script; the picture of the end in snap/ shows 337,960
sh recordings/play.sh report control NEWFOLDER    # its control: 3,328,160
sh recordings/play.sh report second        NEWFOLDER   # the whole game with 3,335,360 points; also watch
sh recordings/play.sh report secondcontrol NEWFOLDER   # its control: 3,325,560
sh recordings/play.sh report perfect NEWFOLDER    # 3,333,360
sh recordings/play.sh watch  full    NEWFOLDER    # with coins during play: 3,350,500 points, 4 h 47 min
sh recordings/play.sh watch  one     NEWFOLDER    # 3,340,670 points; the error comes after 23 min 11 s
sh recordings/play.sh watch  gain    NEWFOLDER    # the short game: the error comes after 10 min 38 s
sh recordings/play.sh watch  loss    NEWFOLDER    # after 9 min 56 s
sh recordings/play.sh nocoin full    NEWFOLDER    # control: the same inputs without the coins put in during play
sh recordings/play.sh late   full    NEWFOLDER    # control: these coins one frame later
```

On Windows run it in Git Bash and give both paths in the form `C:/...`. The script uses a new folder and one of the two files in `recordings/cfg`, which hold nothing but the switches. The games on one coin are lists of inputs, two bytes for each frame, which a script gives to MAME's input ports. The script only reads the memory.

Tested on Windows 11 with Git Bash; not tried on Linux or macOS. The script needs `gzip` and `sha256sum`.

**Your ROM set.** MAME checks it by itself: `mame -rompath ROMS -verifyroms pacman` must say that it is good. If your set is split, `puckman.zip` has to be there too. The files and their SHA-1:

| file | SHA-1 |
|---|---|
| pacman.6e | `e87e059c5be45753f7e9f33dff851f16d6751181` |
| pacman.6f | `674d3a7f00d8be5e38b1fdc208ebef5a92d38329` |
| pacman.6h | `8e47e8c2c4d6117d174cdac150392042d3e0a881` |
| pacman.6j | `d4a70d56bb01d27d094d73db8667ffb00ca69cb9` |
| pacman.5e | `06ef227747a440831c9a3a613b76693d52a2f0a9` |
| pacman.5f | `4a937ac02216ea8c96477d4a15522070507fb599` |
| 82s123.7f | `8d0268dee78e47c712202b0ec4f1f51109b1f2a5` |
| 82s126.4a | `19097b5f60d1030f8b82d9f1d3a241f93e5c75d6` |
| 82s126.1m | `bbcec0570aeceb582ff8238a4bc8546a23430081` |
| 82s126.3m | `0c4d0bee858b97632411c440bea6948a74759746` |

## What was checked

| check | result |
|---|---|
| the game with 3,379,260 points in stock MAME 0.289, played completely by the coordinating agent, with a script that only reads memory | 3,379,260; one coin, one start, otherwise only the joystick; no life lost before level 256 |
| the same by another agent with `play.sh report`: every change of the score, compared with what the rules can give in one frame | 3,379,260; nine places are not explained, the nine in the table above. The one at the fourth energizer of level 14 is spread over two frames |
| its control without a wrong addition (33 joystick inputs changed) in stock MAME 0.289, played completely by the coordinating agent, and by another agent with `play.sh report` | 3,291,060; every change is explained |
| its other eight controls in stock MAME 0.289, played completely by the agent that made them | the scores of the table |
| the game with 3,368,860 points and its control without a wrong addition in stock MAME 0.289, by the coordinating agent, and by another agent with `play.sh report`; the other six controls, two by that agent and four by the agent that made them | 3,368,860, where only the seven wrong additions are not explained; 3,300,260, every change is explained; 3,359,060, 3,349,260, 3,339,460, 3,329,660, 3,319,860 and 3,310,060 |
| the game with 3,355,660 points and its control without a wrong addition in stock MAME 0.289, by the coordinating agent, and by another agent with `play.sh report`; the other four controls by the agent that made them | 3,355,660, where only the five wrong additions are not explained; 3,306,660, every change is explained; 3,345,860, 3,336,060, 3,326,260 and 3,316,460 |
| the game with 3,350,560 points in stock MAME 0.289, played completely by the coordinating agent, by the agent that made it, and by another agent with `play.sh report` | 3,350,560; five places are not explained, the five wrong additions |
| its control without a wrong addition, by the coordinating agent, and by another agent with `play.sh report`; its other four controls by the agent that made them | 3,301,560, every change is explained; 3,340,760, 3,330,960, 3,321,160 and 3,311,360 |
| the game with 3,337,960 points in stock MAME 0.289, played completely by the coordinating agent and by the agent that made it, with separate scripts that only read memory | 3,337,960; one coin, one start, otherwise only the joystick |
| the same with `play.sh report`: every change of the score, compared with what the rules can give in one frame | one place is not explained, on level 16. It is spread over two frames: 279,990 to 279,940, the half-finished score, and then to 290,040 |
| MAME's own recording of this game, played back once without any script (`play.sh fast onecoin`) and once with a script that only reads memory | the last screen shows 337,960; 3,337,960 |
| control: the same play with the coin 24 frames later, by the same agents and with `play.sh report` | 3,328,160; every change is explained |
| `play.sh report short` | 109,950, then 109,900, the half-finished score, then 120,000; nothing else that the rules do not explain |
| the whole game with 3,335,360 points in stock MAME 0.289, by two agents with separate scripts, and with `play.sh report` | 3,335,360; the same place, and no other, is not explained |
| its control, by the same agents | 3,325,560; no wrong sum. A frame ends in the middle of the same addition, but later in it (109,950, then 100,000, then the right sum 110,200); the script lists this apart |
| `play.sh watch short`, the whole 12 minutes at normal speed, with the window and the sound turned off; and 25 seconds in a real window on Windows | the jump from 109,950 to 120,000 after 11 min 54 s; the window opens and plays |
| `play.sh watch` for the whole games on one coin | not tried |
| the perfect game on one coin, by two agents | 3,333,360, with the bonus life at 10,000 and at 20,000 |
| the game with 3,350,500 points in stock MAME 0.289, by two agents with separate scripts that only read memory | 3,350,500 |
| every change of the score in it, compared with what the rules can give in one frame | four changes are not explained, the four in the table above |
| the same game without any script | the last screen shows 350,500 |
| control: without the coins put in during play | 3,311,300, which is 4 x 9,800 less, and no wrong change |
| control: these coins one frame later | the same: 3,311,300 |
| the game with 3,340,670 points, all of the checks above | 3,340,670 and one wrong change; both controls 3,330,870 and none |
| both short games, by the agent that made them, a second agent and with `play.sh report` | the scores above, and only the one wrong change |
| control for the short games: without the last coins, or with them one frame later | everything the same up to the last score, which is 20,170 |
| all games with coins during play from the plain input files (`*.inputs`), through MAME's input ports | every change of the score on the same frame as in the recording |
| the game's own addition run for every score from 0 to 9,990 with the interruption at each of 15 places (our emulator) | wrong sums only at the four places named above; 9,800 too many for the 20 scores from 9,800 to 9,990 |

The last row comes from our working notes and was not repeated for this folder.

## What is not known

We do not claim that 3,379,260 is the most on one coin. More errors in one game, or cheaper ones, would give more points. We have no upper limit that includes the error.

## Earlier work

**We found no earlier report of this bug.** We searched on 24 and 26 December 2026; that is no proof that nobody knows it. We also found no tool-assisted game above 3,333,360 on the original program.

- *Read:* the bug page for the arcade game on tcrf.net (opened by a person; four entries, none about the score); the annotated Ms. Pac-Man disassembly in BleuLlama/GameDocs, which describes both ways into
  the routine and marks other bugs, but not this one; the Pac-Man disassembly on cubeman.org; Don Hodges' articles on Pac-Man (archive copies); an article on debigare.com; part of a thread from 2008 on
  classicarcadegaming.com about a wrong picture when an energizer and a ghost are touched together, with no word about the score.
- *Also read:* [perfectpacman.com, 6 September 2021](https://perfectpacman.com/2021/09/06/dot-two/), which lists claims of 1982 and 1983 far above 3,333,360, up to 12,719,060. They were never verified. The article suspects, among other things, the rack-advance switch, and does not speak of a score error. So we do not say that
  ours is the first score above 3,333,360. By "the record score" we mean 3,333,360, the perfect score that is generally accepted.
- *Another machine:* for the 20th Anniversary machine, whose program is different and has a tenth hidden dot, [3,338,420 points were claimed in November 2020](https://www.youtube.com/watch?v=mgonRaE9oJM). That machine has another maximum, so the two scores cannot be compared.
- *Another tool-assisted run:* FitterSpace made one of the [first maze](https://www.youtube.com/watch?v=VYmuyFJ1Xqw) in 2021.
- *Searched:* YouTube (21 searches), the web (31) and GitHub (9).
- *Not seen:* the Fandom wiki, Reddit and the forums of AtariAge, KLOV and Twin Galaxies themselves.

A different kind of score error is known from another game: in Phoenix the score can jump to about 204,000, by Don Hodges' analysis because the program writes past the memory of the score.

## Credits

A project by jfulfo and Claude. jfulfo chose the direction and the game, supplied their own copy of it and made the decisions. Claude, an AI model by Anthropic working as several agents, found the bug, wrote the emulator and the searches, and made the games, the tests and the texts. The project is independent: Anthropic and the makers of Pac-Man and MAME have nothing to do with it.

Thanks to the authors of MAME; to Jamey Pittman for the [Pac-Man Dossier](https://pacman.holenet.info/); to Don Hodges for articles about the program; to the authors of the annotated disassemblies in [BleuLlama/GameDocs](https://github.com/BleuLlama/GameDocs) and on cubeman.org; and to [perfectpacman.com](https://perfectpacman.com/2021/09/06/dot-two/) for the history of the high scores.
