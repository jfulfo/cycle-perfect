# Pac-Man on a board: the details

This belongs to [Would the Pac-Man score bug work on a real 1980 board?](README.md) Everything here is about our model of the board, except the films. A picture lasts 50,688 clocks of the processor, 1/60.606 of a second. Pictures are counted from the end of the reset, beginning with 0.

## The bug in this game

It comes in picture 53,876, 14 minutes and 49 seconds after the reset. Pac-Man eats the second energizer of level 9 (50 points) and in the next picture a ghost (200 points). The interrupt falls into the addition of the 50 points; [what happens then](../pac-man/README.md#what-goes-wrong) is explained with the first game. The score goes from 129,990 to 129,940, the half-finished sum, and then to 140,040. The right sum is 130,240.

The control has the coin five pictures later. Its joystick moves are the same, all six pictures later, except in five pictures at the bug itself. With exactly the same moves it also ends with 3,327,880.

The moment has to fit to about ten clocks. That is why single waits matter.

## The rule for the waits

Read in the diagram: a read of the shared memory waits one clock if its second clock falls into the half of the bus time that belongs to the picture (the signal 2H is high). Writes, reads of the program, the inputs, the refresh and the acknowledge of the interrupt never wait. The vertical blank always begins at the same place of this pattern, so nothing about it is left to chance.

## What the model was compared with

| compared with | how much | result | independent of us? |
|---|---|---|---|
| perfectz80, the transistors of a Z80 taken from photographs of the chip | 330 pictures around the bug and 330 of the control, for this game and for an earlier one; 400 pictures from power-on | every control pin the same at every half clock. From power-on only the stack pointer differs, before the program sets it | the processor, yes. The wait and interrupt signals came from our model |
| zexdoc and zexall, two tests of the Z80's instructions | all 67 groups each | all passed, in both of our processors | yes for what the instructions do, not for their timing |
| the Pac-Man core of MiSTer, as published | from power-on | **does not match** | yes, but probably made from the same diagrams |
| the same core with its processor corrected in three places | the bug and the control, loaded 10 pictures before the bug, about 21 pictures each; and 906 pictures from power-on, with coin and start | every instruction at the same clock. The memory is the same except for one byte in one picture of the control: the two snapshots were taken 4 clocks apart | as above |
| our model of the gates with our fast model | this game from power-on until after the bug, 54,400 pictures and 277 million instructions; an earlier game, 48,716 pictures | equal: clock and registers after every instruction, memory after every picture | no, both are ours |
| the fast model without waits with MAME | our game of 3,379,260 points, whole | the same score and all nine wrong additions | yes, but MAME has no waits either |

**The three corrections.** The published core did not match our model, and the differences were the lengths of three operations. The copy of the chip and Zilog's manual (UM008005-0205) both have our numbers:

| operation | MiSTer core | chip and manual | page in the manual |
|---|---:|---:|---:|
| RET | 11 clocks | 10 | 260 |
| OUT (n),A | 10 | 11 | 279 |
| interrupt, mode 2 | 21 | 19 | 26 |

This comparison tests how we read the diagram and wrote it down. It cannot find a mistake in the diagram itself.

**The delays of the gates** made no difference: the model of the gates did the same with typical, slowest and very short delays in the first 1,000 pictures, with 16 random sets in the first 200, and with the slowest ones around the bug. The wait signal was always stable at least 116 nanoseconds before the processor looks at it, and 70 are needed.

**The first clock after the reset.** The diagram does not say at which clock the first instruction begins. We tried eight, 1 to 8. The bug came in all of them, for A and for B, and never in the control.

## The tunnel byte

The program looks up the colour of the maze under each ghost, to see whether it is in the tunnel. In the hidden part of the tunnel the address points to a place without memory, 4800 to 4BFF. If the value that comes back is exactly 1B, the ghost is still "in the tunnel" and stays slow. MAME gives BF there, and calls its tests of the real value inconclusive.

**Recording A** makes no such read while a level is played. 265 are left, all in the films after levels 2, 5, 9, 13 and 17.

- **115 come before the bug.** We tried a single 1B at each of them: the wrong addition is lost every time. The next level begins in the same picture and looks the same, but the program runs 8 or 14 clocks earlier inside the picture.
- **150 come after it.** We tried a single 1B at 20 of them, and the full score stayed every time.

How often recording A gives the full score, if the byte is not always the same:

| first clock | never 1B | the last byte of the picture | the same, with noise | 1B once in 33 | 1B every second time | always 1B |
|---|---|---|---|---|---|---|
| 3 | 1 of 1 | 1 of 1 | 6 of 6 | 0 of 6 | 0 of 6 | 0 of 1 |
| 5 | 1 of 1 | 1 of 1 | 3 of 4 | 0 of 4 | 0 of 2 | 0 of 1 |
| 6 | 1 of 1 | 1 of 1 | 4 of 4 | 0 of 4 | 0 of 2 | 0 of 1 |

"The last byte of the picture" is our guess of what is left on the wires: what the picture read one pixel earlier. It is 1B in about 3 of 100 reads of an ordinary game, but in none of the 265 here. If the byte were 1B by pure chance, once in 33 reads, about 3 of 100 games would get through the 115 reads without one; with any of the 256 values equally likely, about 64 of 100.

**Recording B** is made for "always 1B" and gives 3,337,680 there. It goes wrong on level 3 if the byte is never 1B.

## What films of machines show

In the attract mode Pac-Man eats four ghosts, and in the model the places of the 200, 400, 800 and 1600 depend on the tunnel byte. We read them from films of machines by eye. The numbers are the middle of each figure in pixels, on a picture 224 pixels wide, with an error of 1 to 4 pixels.

| | is a board seen in the film? | 200 | 400 | 800 | 1600 |
|---|---|---|---|---|---|
| **model, never 1B, or the last byte of the picture** | | 79 | 111 | 141 | 174.5 |
| **model, always 1B** | | 109 | 168 | 198 | 236.5, out of view |
| [Midway cocktail table](https://www.youtube.com/watch?v=wS3Al_x8V6I), TNT Amusements | yes | 78.6 | 110.5 | 140.7 | 171 to 174 |
| [Midway upright](https://www.youtube.com/watch?v=FO7oanyMGqE), TNT Amusements | yes | 80 | 109 to 110 | not in view | not in view |
| [Midway board on a bench](https://www.youtube.com/watch?v=ccJbrYUIggU), MikesArcade.com | yes | 79.8 | 110.8 | not in view | not in view |
| [Japanese board](https://www.youtube.com/watch?v=XddagRCzzsg), ctrl-alt-rees | yes | 78.5 | 110.5 | 140.5 | 174 |
| [Japanese machine](https://www.youtube.com/watch?v=_4wqT2D_ZeI), Deutsches Flipper- und Arcademuseum Seligenstadt, filmed by daddlertl | no | 78.0 | 109.4 | 139 | 174.3 |
| four films by David Race, channel proveall ([1](https://www.youtube.com/watch?v=uGnPTtdimTs), [2](https://www.youtube.com/watch?v=N4CtIgDZs9E), [3](https://www.youtube.com/watch?v=-uClyAeFmOo), [4](https://www.youtube.com/watch?v=nyQCXn9G4GM)), perhaps all of one machine | in the second | 77 to 79 | 109 to 110 | 139 | 171 to 175 |

The four films by David Race also show the whole demo game. From the first movement until Pac-Man is caught it takes 45.15 to 45.18 seconds; the model gives 45.1, or 40.0 with "always 1B". The first of them is a whole perfect game, with all five films between levels. Their lengths, with an error of about 0.05 seconds:

| film after level | David Race's machine | model, never 1B, or the last byte of the picture | model, always 1B |
|---|---:|---:|---:|
| 2 | 10.84 s | 10.82 s | 11.02 s |
| 5 | 8.78 s | 8.76 s | 8.96 s |
| 9 | 8.97 s | 8.94 s | 9.34 s |
| 13 | 8.94 s | 8.94 s | 9.34 s |
| 17 | 8.97 s | 8.94 s | 9.34 s |

All of this agrees with "never 1B" and with "the last byte of the picture", which the films cannot tell apart, and not with "always 1B".

**A rare 1B stays possible.** In the model it can move the 1600 by 8 pixels. In the seven films that show the 1600 it is not moved. If all these machines were alike and 1B came once in 33 reads, that would happen by luck in about 3 of 100 cases. Four of the seven are perhaps one machine, so this says less than it seems to, and a still rarer 1B would not show at all. The Japanese machines may run a different program.

None of the makers of these films has anything to do with this project.

## For a replayer

**The format.** Two bytes for each picture, from the end of the reset on. First byte: 1 up, 2 left, 4 right, 8 down, 32 coin. Second byte: 32 start button. A bit is set while the switch is closed.

**When to change the inputs.** In the model the program reads them in the first 34,312 of the 50,688 clocks of a picture, counted from the start of the vertical blank. The last 5 milliseconds are free.

**The coin.** Without waiting for READY!, only the coin and the start button may move, not the joystick:

| | coin in picture | |
|---|---|---|
| A | 725, 726, 727 | the wrong addition comes |
| A | 723, 724, 728 | the right sum |
| A | 722, 729 | the game goes wrong on level 1 |
| B | 761, 762 | the wrong addition comes |
| B | 759, 760, 763 | the right sum |

**Waiting for READY!** In the model READY! disappears exactly in the picture in which play begins, at all 259 starts in this game. A replayer that begins the moves of each level there does not depend on how long the films last. We tried the coin in all 120 pictures from 727 to 846, two seconds, with recording A: the wrong addition came with 727, 783, 784, 785, 788 and 846, about one in twenty.

It does not always save the bug, because that depends on clocks and not on pictures: with 1B once in 33 reads it worked in 5 of 16 runs.

`play.c` can show all of this; its first lines list the options. For example, with the recording unpacked to the file `a`:

```sh
cc -O3 -o play play.c && gzip -dc recordings/recording-a-3337680.inputs.gz > a
./play ROMDIR a until=54500 coin=784 ready=1        # ROMDIR holds the unpacked files of pacman.zip
./play ROMDIR a until=54400 one=60                  # a single 1B, at read 60
```

## A person's chance

Only level 9 was simulated, with another route than in recording A: 50 pushes of the joystick, one of them exact to one picture. Levels 1 to 8 were taken as already played, the same every time. 3,000 tries each:

| the player | tries with the wrong addition |
|---|---:|
| every push somewhere in its window | 90 (3.0 %) |
| typical error 2 pictures, the exact push always hit | 53 (1.8 %) |
| typical error 3 pictures, the exact push always hit | 45 (1.5 %) |
| typical error 2 pictures, 1 picture for the exact push | 24 (0.8 %) |

That the clock is right only about once in ten times is already in these numbers. The chance to reach level 9 as planned is not. The programs for this simulation are `hum2.c` and `humA.sh` in [search/fast](search/README.md).

## The diagrams

Midway, "Pacman B Version Logic Board Circuitry" and M051-00932-B030, the replacement of chip 285, in the [parts and operating manual of December 1980](https://archive.org/details/pac-man_parts_and_operating_manual_dec_1980_ptm) (pages 32 and 36) and, easier to read, in a [manual of Ms. Pac-Man](https://archive.org/details/arcademanual_ms_pacman_p4), both at the Internet Archive. No part of them is in this repository.
