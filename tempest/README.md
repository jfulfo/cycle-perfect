# Tempest (arcade): the player's controls make the machine run a program of our own

![Two lines of thin red and blue letters on a black screen: THIS TEXT IS NOT / IN THE GAME](text.png)

**Tool-assisted: from power-on, the knob and the buttons alone make arcade Tempest (Atari, 1981, revision 1) run a program that is not in the game. It writes this text on the screen.** Nothing else touches the machine: the recording holds one coin, the knob and four buttons, and it takes 13 minutes.

**Status: TESTED**, in stock MAME 0.289. There are two recordings; both end with this picture.

We found no earlier case of a player's inputs making an arcade game run their own program (searches of 25 and 26 December 2026). The bug that it starts from is old and well known; [who found what](#what-was-known-before) is below.

## How it works

**1. A trap for copies that also caught the real game.** Tempest checks that nobody has changed its copyright line. If the check fails, the game punishes the copy: from 180,000 points on it takes the last two digits of the score as a place in its own memory and adds 1 there, again and again, about 27 times a second. In revision 1 one number in that check is wrong, so real machines failed it too. Players soon had a list of score endings: 06 filled the credits up to 40. Atari wrote to its customers about the "Tempest Program Bug" on 4 December 1981 and sent a corrected chip.

**2. The trap stays armed during a game.** The title screen arms it, and the choice of the starting level disarms it again. So nothing happens during a normal game, only after it, when the title screen has come back and the old score still stands; that is when the players' score endings worked. Our game begins during the demo after the title, with the start button and the fire button in the right moment. The level choice never appears, and a game on one coin starts on level 1 with the trap still armed.

**3. Nine spikes, carved to exact heights.** Some enemies, the spikers, leave a spike in their lane. The game keeps the height of each of the 16 spikes as one number, side by side in its memory. Our player lets spikers draw and shoots spikes shorter until nine of them have exactly the heights below, in hexadecimal; the smaller the number, the longer the spike. Some heights come only at the enemies' speed on level 32 and others only at that on level 44. The player gets from one to the other with the score: while it ends in 46 the level number rises, while it ends in 48 the lives do. Then a life is lost: the game loads the speeds of level 44 and leaves the spikes standing.

![The well of level 44 with its red spikes. Around it, from the left over the bottom to the right, the nine numbers A7, 40, A5, 4C, 65, 51, 95, 6E, 60. The other seven spikes have no number](spikes.png)

**4. The game reads the spikes as a program.** For one moment the score ends in 01. That changes the number by which the game picks its drawing routine from a list of addresses, from 0 to 1. Only even numbers are meant to be there. With 1 the game takes half of one address and half of the next, and the result is the place where the first of the nine spikes is stored. To the processor those nine numbers are five instructions:

```
A7 40   LAX $40      take the last two digits of the score as a place
A5 4C   LDA $4C      take the buttons
65 51   ADC $51      add the position of the knob
95 6E   STA $6E,X    write the sum to that place, counted from $6E
60      RTS          back to the game
```

**5. The spikes load the rest.** Now shots choose the place, because they change the score, and the knob and the buttons choose the number. In this way the player writes a loader of 19 bytes. It takes one byte for each press of a button and brings a second one, which takes a byte for each frame of the picture. That one brings our program, 107 bytes, which puts the text on the screen. [All four programs, with comments](programs.txt)

| recording 1, frame (60 a second) | what happens |
|---:|---|
| 1,920 | the title screen arms the trap |
| 2,671 | the game begins on level 1, with the trap armed |
| 40,278 | level 32: the first of the nine heights is right |
| 40,987 | 180,030 points: the trap begins to act |
| 41,783 | the lost life that brings the speeds of level 44 |
| 45,468 | all nine heights are right |
| 46,216 | score 415,901: the spikes run as a program, and the screen goes dark |
| 46,593 | score 425,993: the first loader starts |
| 47,284 | our program starts, 13 minutes and 8 seconds after power-on |

The words are ours. The shapes of the letters are the game's.

## See it yourself

You need [MAME](https://www.mamedev.org) **0.289** and your own ROM set `tempest1`. The game is not included; the [chips](#the-right-rom-set) are listed below. In this folder:

```sh
export MAME=/path/to/mame ROMS=/folder/that/holds/the/set
sh play.sh watch NEWFOLDER        # in a window: fast up to the last 40 seconds, then at normal speed
sh play.sh watch NEWFOLDER 1      # the same, all 13 minutes at normal speed
sh play.sh check NEWFOLDER        # recording 1, no window: about a minute on our PC
sh play.sh both NEWFOLDER         # both recordings and a control: about three minutes
```

On Windows use Git Bash and paths like `C:/...`. `NEWFOLDER` is a folder that does not exist yet: the machine has to start without saved high scores. `watch` takes no keyboard or joystick, so that no key can disturb the game; close the window with its X. The text stays until then.

`check` and `both` also read the memory of the game, print the steps of the table above, compare our program byte by byte and end with `OK` or `FAILED`. The last picture is saved as `end.png`.

**The control** is recording 1 without one shot, in frame 46,562. The writing then goes wrong, and the machine restarts.

**The recordings** are plain text, packed with gzip: one line for each frame from power-on, two characters in a line. The first is the character with the code 48 + 1 (coin) + 2 (start 1) + 4 (fire) + 8 (superzapper) + 16 (start 2), for the buttons that are held. The second is the position of the knob, 0 to F. `48` for example means: fire is held, the knob is at 8.

## What was checked

| check | result |
|---|---|
| both recordings in stock MAME, from power-on, by the agent that made them, twice each | the text, and still there 600 frames later |
| the same by the coordinating agent, recording 1 twice and recording 2 once | the same |
| the same by the agent that wrote this page, with `play.sh both` and `play.sh watch` | the same, with our 107 bytes in the memory and the processor inside them |
| the control: one shot left out | the machine restarts; no program of ours |
| five lines near the end of recording 1 changed, those that bring three letters | the screen shows THIS TEXT IS NOT / IN THE NOTE: the text really comes from the controls |
| the flags of the game's other traps of this kind, read in every frame until our loader starts | never set. One of them looks for a sound chip that is not Atari's, and early emulators set it off; our recordings do not use it |
| two normal games, with a choice of the starting level | the choice disarms the trap |

Both recordings are the same game for the first 45,951 frames, more than 12 minutes. From there on they go different ways.

## What was known before

- **The score endings**, by players of the 1980s. The magazine JoyStik described [how a score that ends in 46 lets the next game begin on any level](https://archive.org/details/joystik_magazine-1983-04) (April 1983, page 41) and printed [a list of 21 endings](https://archive.org/details/joystik_magazine-1983-09) (September 1983, page 60). The list also has two effects in a game that is played during the demo: 46 gives a level with the wrong enemies, and 48 gives 255 lives. These are the two that we use in step 3.
- **The bug and its repair**, by Atari. The bulletin is quoted in [MAME's source](https://github.com/mamedev/mame/blob/mame0289/src/mame/atari/tempest.cpp).
- **Why it happens.** The commented program listing of the [Tempest Code Project](https://web.archive.org/web/20170704084629/http://ionpool.net/arcade/tempest_code_project/tempest_code_project.html), begun by Josh McCormick in 1999, names the instruction that adds 1 at the place given by the score. Rob Hogan (mwenge) explains the whole bug, with the wrong number in the check, in [a chapter of TempestVsTempest](https://github.com/mwenge/TempestVsTempest/blob/master/src/tempest_program_bug.tex). Dave Theurer, who made the game, is said to explain it himself at the end of [this talk](https://www.youtube.com/watch?v=41TbGi7u598); we have not heard it. [The Cutting Room Floor](https://tcrf.net/Tempest_(Arcade)) describes the traps of the game one by one, this one as always active in revision 1. In our tests the choice of the starting level disarms it until the next title screen, which is why our game skips that choice.
- **How the game is built.** We read [Atari's own program text](https://github.com/historicalsource/tempest), which is public, and the [disassembly by tcottrill](https://github.com/tcottrill/Tempest-Full-Disassembly-and-C-Port), which also has the exact limit of 180,000 points.

**What we have not found anywhere:** the trap kept armed in a normal game on one coin, spikes used as a program, and a program of one's own started with the controls. TASVideos could not be searched by us, so this may be incomplete.

## Limits

- **In MAME only.** No arcade machine was tried. The recordings depend on exact timing and on the random numbers of the sound chip, so on a real board they would hardly work as they are.
- **Revision 1 only**, with its default switches. Later chips have the corrected number.
- **The first spike, A7, is an undocumented instruction.** The 6502 processors of the time are known to run it, and MAME does; we tested no chip.
- **Nobody can play this by hand.** Shots and turns are exact to one frame.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## The right ROM set

`mame -verifyroms tempest1` must say that the set is good. Revision 1 has the chip 136002-117 at J1, with the SHA-1 `470d914fa52fce3786cb6330889876d3547dca65`; it is the one with the wrong number. The sets `tempest2` and `tempest3` have 136002-217 there, the chip that Atari sent as the correction.

## How it was made

An emulator of our own runs the game about a thousand times faster than the real machine. On it a program played levels 32 and 44 over and over, went back whenever something went wrong, and kept what brought the spikes nearer to the nine heights. That one level is not enough was found by calculation: at one speed the spikers can leave only about 80 of 208 heights. A second program searched for the shots and turns that write the loader, this time directly in MAME. Everything counts only because stock MAME plays it from power-on. The programs are in [search](search/README.md).

A project by jfulfo and Claude. jfulfo chose the direction and the game, supplied their own copy of it and made the decisions. Claude, an AI model by Anthropic working as several agents, found the way, wrote the emulator, the searches and the programs, and made the recordings, the tests and this text. The project is independent: Anthropic and the makers of Tempest and MAME have nothing to do with it.
