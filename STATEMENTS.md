# Every claim in one sentence

State of 26 December 2026. Everything here was made by AI agents (Claude). No console or arcade machine was used.

## How results are checked

A recording is a fixed list of inputs. Played from power-on in the emulator version that its page names, with nothing else touching the controls, it gives the same result each time. These recordings were replayed whole, from power-on, by at least one agent that had not made them:

- in stock MAME 0.289: the Pac-Man game with 3,379,260 points, the one with 3,337,380 points and the perfect game in 3:08:31; both Tempest recordings with our text; the Donkey Kong game with 3,002,800 points and the one with seven rivets on 22-6; Pole Position
- in BizHawk 2.11.1: Punch-Out!!; both Super C recordings; the Castlevania recording; both Castlevania III recordings; the Contra recording

Other people wrote these emulators. The pages say who played what, controls and smaller games included. What each status word means:

**TESTED** means: played in emulators, with controls; not proved. **SEARCHED** means: a program tried every choice in our model of the game; the model and the rules that shorten the search were tested, not proved. **PROVED (kernel only)** means: a proof about our model of the machine, every step checked by Lean. **PROVED (trusts compiler)**: the same, but some large computations ran as compiled code. Models were tested, not proved: [how, and against what](MODELS.md). If a sentence here and a file `Statement.lean` differ, that file counts.

Where the page says "in our model", a result rests on a model of our own and not on an emulator by others. As far as we know, nobody outside the project has repeated or reviewed any of these results yet. When somebody has, it will be written here.

## Pac-Man

All games run on the original 1980 program (MAME set `pacman`) in stock MAME 0.289.

| claim | label | main limit |
|---|---|---|
| A tool-assisted game scores 3,379,260 on one coin, beating the record score of 3,333,360 by 45,900, by nine wrong additions of the game, on levels 9, 12 and 13 once each and on levels 14, 16 and 18 twice each. | TESTED | In the emulator only: a real board makes the processor wait where MAME does not, so the recording would not work there as it is. We think that no person can play it. |
| A tool-assisted game on one coin scores 3,337,960 by one wrong addition on level 16, and another one 3,335,360 by one on level 8. | TESTED | The same. |
| With five more coins during play, a tool-assisted game scores 3,350,500. | TESTED | The same. A separate category, because the coins cause the wrong additions. |
| We found no earlier report of this bug. | searches of 24 and 26 December 2026 | Not seen: the Fandom wiki, Reddit and three forums. On another machine, whose program and maximum are different, 3,338,420 was claimed in 2020. |

Not claimed: that any of these scores is the highest possible, that the recordings work on an arcade machine, or that nobody knew the bug.

## Pac-Man, a fast perfect game

Played on the same program (MAME set `pacman`), without the bug.

| claim | label | main limit |
|---|---|---|
| A tool-assisted perfect game, 3,333,360 points on one coin, takes 3:08:31.4 from the start button to the last dot, the fastest perfect game we know of. | TESTED | In stock MAME 0.289 only; no real machine. Made by a search program: no human record. The fastest one by a person that we know of is David Race's 3:28:49 of 2013. Not shown to be the shortest possible; a faster game can very probably be made. |
| We found no earlier complete tool-assisted perfect game with a time. | searches of 25 and 26 December 2026 | Parts of one existed before: levels 1 to 21 (2023) and single boards of level 21. |

## Pac-Man, a level that a person could play

Played on the same program (MAME set `pacman`), with the bug, at the factory setting with 3 lives.

| claim | label | main limit |
|---|---|---|
| A tool-assisted game with one coin before the game, the start button and the joystick scores 3,337,380, beating the record score of 3,333,360 by 4,020, by one wrong addition on level 9. | TESTED | In stock MAME 0.289 only; not seen on a real machine. No person has done it, and the levels around level 9 are machine play in the recording. |
| On its level 9 one push of the joystick is exact to one frame; the other 83 have 9 frames or more. With all of them right the wrong addition came in 699 of 4,200 simulated plays. | TESTED | In our own emulator, with every push at a random moment in its window. A person's chance, 1 in 30 to 1 in 60 for each game, is an estimate. |

## Pac-Man, in our model of the real board

Played on the same program, at the factory setting with 3 lives, in our model of Midway's board, which makes the processor wait where the circuit diagram says so.

| claim | label | main limit |
|---|---|---|
| In our model of the board a tool-assisted game with one coin, the start button and the joystick scores 3,337,680 points, 4,320 above the perfect score of 3,333,360, by one wrong addition on level 9. | TESTED | In our model only: not in stock MAME, and nobody has tried it on a real board. It fails if a read at an address without memory gives the value 1B even once in the 115 such reads before the wrong addition; the diagram does not say what comes back. Read from Midway's diagram; Namco's own chip and boards were not studied. |
| If that read always gives 1B, a second tool-assisted recording scores the same in the model. | TESTED | In our model only. Nine films of machines agree with "never 1B" and not with "always 1B". |

## Castlevania

Played on the American version (NES), first revision, in BizHawk 2.11.1 and Mesen 2.1.1.

| claim | label | main limit |
|---|---|---|
| From power-on, a tool-assisted recording of two controllers alone takes the game from stage 5 straight to its whole ending, with the last button in frame 9,377 (2:36.03), by making the game run the buttons as a program. That is 1:58.4 faster than the fastest tool-assisted run we know of, 4:34.431 by eien86, sharkface and Challenger, timed in the same way. | TESTED | It needs very exact timing: in Mesen it works from power-on in 1 of 7 start phases. A real console was not tried, and it may fail there. Frames 1 to 9,000 are from their run, and the crash was known before; ours are the last 377 frames and the way from the crash to the ending. It skips everything after stage 5, Dracula too. |
| We found no earlier jump to the ending in a cartridge version of the game, and no faster tool-assisted run. | search of 26 December 2026 | TASVideos, speedrun.com, tcrf.net and Reddit were not searched directly. Code execution in the game is not new: SBDWolf started the credits that way in the Disk System version in 2024, with a program in the save data whose last jump was made of held buttons. |

## Castlevania III

Played on the American version (NES), in BizHawk 2.11.1, the second recording in Mesen 2.1.1 too. Ours is not the fastest way through the game, and running the buttons as a program here is not ours first: in October 2024 scrimpeh [completed a new game that way in 1:12.83](https://www.youtube.com/watch?v=B3HiJJ_jZSQ), about six minutes sooner than ours, through the hidden stage select and Dracula, in an emulator.

| claim | label | main limit |
|---|---|---|
| From power-on and a new game, a tool-assisted recording of two controllers alone takes the game from the clock tower, the second stage, straight to its whole ending, with the last button in frame 25,948 (7:11.76), by making the game run its own memory as a program, without the stage select and without Dracula. | TESTED | Not the fastest: scrimpeh's 1:12.83 is. In BizHawk only: the jump rests on what BizHawk answers where nothing is connected, so it cannot work in Mesen as it is, and we do not expect it to work on a console. No real console was tried. It skips everything after the clock tower, Dracula too, and a few letters in the ending are damaged. The way out of the stairs was known before. |
| A second recording on the same way, with another last part, has its last button in frame 26,346 (7:18.38) and works in BizHawk and in Mesen. | TESTED | It needs very exact timing: in Mesen it works from power-on in 1 of 7 start phases. No real console was tried, and it may fail there. |
| We found no earlier jump straight to the ending in this game. The fastest run from a new game that we know of without running memory as a program is 14:05.691 by zggzdydp and scrimpeh. | search of 26 December 2026 | Of TASVideos we have read only scrimpeh's post on the 1:12.83, which names a jump to the credits as perhaps possible, and the authors' notes on the 14:05.691; speedrun.com, tcrf.net, Reddit, GameFAQs and Bilibili could not be read. |

## Super C

Played on the American version (NES) in BizHawk 2.11.1 and Mesen 2.1.1.

| claim | label | main limit |
|---|---|---|
| From power-on, a tool-assisted recording of two controllers alone takes the game from level 1 to its full credits, with the last button in frame 4,802 (1:19.90), by making the game run the buttons as a program. | TESTED | It needs very exact timing: in Mesen it works from power-on in 2 of 7 start phases. A real console was not tried, and it may fail there. With the code for 10 lives and opposite directions pressed at once. Another kind of run than those that play the game through. |
| In a second one the buttons type a program that is not in the game, 254 bytes, with the last button in frame 5,113 (1:25.08). It writes THIS TEXT IS NOT IN SUPER C / TYPED WITH TWO CONTROLLERS / NOW THE ENDING on the screen and then starts the full credits. | TESTED | The same limits as for the credits. |
| We found no earlier jump to the credits or code execution in this game. | search of 26 December 2026 | TASVideos, speedrun.com, tcrf.net and Reddit were not searched directly. Running controller input as code is a known technique in other games. |

## Contra

Played on the American version (NES) in BizHawk 2.11.1 and Mesen 2.1.1. The jump to the ending in this game is not ours first: [contra-ace](https://github.com/Cattn/contra-ace) by Cattn does it from the first boss, 1:16 after power-on, by another glitch, and was published earlier on the same day.

| claim | label | main limit |
|---|---|---|
| From power-on, a tool-assisted recording of two controllers alone takes the game from the first level, long before its boss, to its whole ending, with the last button in frame 3,486 (58.00 s), by making the game run the positions of its bullets as a program. | TESTED | It needs very exact timing: in Mesen it works from power-on in 1 of 7 start phases. A real console was not tried. With two players and the code for 30 lives. A few figures of level 1 stay in the pictures of the ending. Another kind of run than those that play the game through. |
| We know of one earlier jump to the ending in this game, contra-ace by Cattn, and found no other. | search of 26 December 2026 | We have read its description and not played it. The project ratnes has been searching for one since 25 December, without a result so far. TASVideos, speedrun.com, tcrf.net and Bilibili were not searched directly. |

## Tempest

Played on revision 1 of the program (MAME set `tempest1`) in stock MAME 0.289.

| claim | label | main limit |
|---|---|---|
| From power-on, two tool-assisted recordings of the controls alone (one coin, knob, buttons) make the machine run a program that is not in the game, 107 bytes, which writes THIS TEXT IS NOT / IN THE GAME on the screen. | TESTED | In MAME only; no arcade machine was tried. Revision 1 only: later chips have the bug corrected that it starts from. The first of the nine spike numbers is an undocumented instruction of the processor. |
| We found no earlier case of a player's inputs making an arcade game run their own program. | searches of 25 and 26 December 2026 | TASVideos could not be searched by us. The bug itself, the score endings and their effects were known from the 1980s on. |

## Dragster

| claim | label | main limit |
|---|---|---|
| On the NTSC cartridge no legal race shows less than 5.57 seconds, and 5.57 is reached, in our model of the console. | PROVED (kernel only) | Legal means: neither a false start nor a blown engine. The time itself was known before. Another machine-checked proof appeared on 24 December 2026 (US time), before ours. |

## Game Boy Tetris

| claim | label | main limit |
|---|---|---|
| For every start-up state in a large set there are button presses with which the original cartridge is, from some point on, never game over and completes rows again and again, in our model of the console. | PROVED (trusts compiler) | The buttons depend on the start, which nobody can see on a console. |
| For the documented start of DMG-CPU A/B/C one list of buttons, in this repository, does it. | PROVED (trusts compiler) | One exact start-up timing. |

## Donkey Kong 22-6

| claim | label | main limit |
|---|---|---|
| The rivet screen of level 22 (22-6, US set 1) is never completed, whatever the player and the enemies do, in our model of the machine. | PROVED (trusts compiler) | That the game starts the screen as we assume was tested on 679 starts, not proved. Calculated in 2016 by £e_Nécroyeur; we add the proof. |
| A tool-assisted game from power-on removes seven of the eight rivets of 22-6. | TESTED | Works in stock MAME 0.289, not in BizHawk 2.11.1. Seven is the best that we found. |

## Donkey Kong, the first screen

| claim | label | main limit |
|---|---|---|
| A tool-assisted game of the unchanged program (US set 1) scores 3,002,800 points on the first screen, from power-on, on one coin. | TESTED | In stock MAME 0.289 only. The recording ends because we stopped it, not because something in the game did. There is no known upper limit to the score this way; for MAME there is no proof that it can go on without end. The idea and the way to hold the barrels back were named by Jeffw in 2013. No human record. |
| In our model of the arcade board, a tool-assisted round of 589,824 frames on the first screen adds 1,000,000 points and ends in the same complete state in which it began, 1,082,291 frames after power-on. | TESTED | Not in MAME and not shown on a real board. Five rounds were played. It holds for one setting of two clocks that the drawing of the board leaves open, and for 1.9 % of the moments at which the reset can end. No formal proof for this model. |
| In a simpler model, without the waits at the video memory, 329,992 frames and then any number n of rounds of 589,824 frames end in one and the same state, with 1,153,500 + n x 2,000,000 points added. | PROVED (trusts compiler) | Only for the simpler model. It says nothing about the round above, MAME or a real board. |

## Punch-Out!!

| claim | label | main limit |
|---|---|---|
| A tool-assisted movie, changed from McHazard's published run, reaches the last knockdown 416 pictures (6.9 seconds) sooner in real time than that run, and is 26.6 seconds slower on the clocks of the game. | TESTED | McHazard's run puts the clocks of the game first. The larger part of the gain follows an idea of p0008874. American cartridge, revision PRG1, played in BizHawk 2.11.1; no console was tried with it. A faster movie probably can be made. |

## Punch-Out!!, the fight against Tyson

| claim | label | main limit |
|---|---|---|
| No fight against Tyson that ends before 1:58.61 (clock frame 2,383) was found in a full search of our model, and 1:58.61 can be reached. | SEARCHED | Not proved: the model and the rules that count situations as equal were tested only. American cartridge, revision PRG1; two starts searched, both by password. The time is the clock of the game. No console was used. No record: tool-assisted fights reached 1:58.61 long before us. |

## Barnstorming

| claim | label | main limit |
|---|---|---|
| Game 1 is never finished before movie frame 912, and never by a movie of 833 frames or fewer; both 912 and 834 are reached, in our model of the console. | PROVED (kernel only) | Assumed: the plane touches things where our tables say so (compared with one other emulator), keys hold still within a frame, no Reset in frame 0, no Select. |

## Pole Position

| claim | label | main limit |
|---|---|---|
| A tool-assisted game of Atari version 2 (MAME set `poleposa2`) scores 68,612.28 points, counted as the correct sum of all awards. | TESTED | In stock MAME 0.289 only, whose own screen shows 68840 because it adds some decimal numbers wrongly (found and corrected by tpaxia). No real board; other versions of the program may give other scores. Not shown to be the highest possible. No human score. |

## NES Tetris

| claim | label | main limit |
|---|---|---|
| From one exact power-on state there are button presses with which the original cartridge never ends the game and completes rows again and again, in our model. | PROVED (trusts compiler) | One rule of the hardware, on which emulators disagree, is assumed. No console was tried. |
| The same for every power-on state of the model, unless the memory holds one pattern of five bytes. | PROVED (trusts compiler) | The buttons depend on the start. The same rule is assumed. |
| A movie of 84 minutes goes from level 18 to 255, through the wrap to level 0, and ends on level 1. | TESTED | In emulators only: 320 of 320 random starts in ours; Mesen and NesHawk agree, and it plays to the end in `tools/clocked` of ratnes. |
