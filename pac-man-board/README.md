# Would the Pac-Man score bug work on a real 1980 board?

**In our model of the board, built from its circuit diagram, yes: a tool-assisted game on one coin reaches 3,337,680 points, 4,320 above the perfect score of 3,333,360. Nobody has tried it on a real board, and we have none.** It is not a game for stock MAME: it is made for the timing of the model.

**Status: TESTED**, in our model only. The bug is the one of [our best game, 3,379,260 points](../pac-man/README.md), which was played in stock MAME: the program sometimes adds points wrongly when Pac-Man eats an energizer and a ghost in just the right moment.

| | level 9 | end of the game |
|---|---|---:|
| the game with the bug | 129,990 becomes **140,040** | **3,337,680** |
| control: the coin 5 pictures later | 129,990 becomes 130,240, the right sum | 3,327,880 |

It is played with coin, start button and joystick only, with the switches as set at the factory: three lives. (The perfect score is counted with five.) A program chose the moves; it is no human record.

## What is different on a board

Pac-Man's processor and its picture share one memory. When the processor reads it at the wrong moment, the board makes the processor wait one clock, about 2,600 times in every picture. MAME 0.289 leaves these waits out. The bug depends on exact clocks, so they matter: in the model, our MAME game of 3,379,260 points goes wrong on level 1. With the waits switched off, the same model plays that game to its end, with all nine wrong additions.

By the diagram the waits are not random. They follow from the position of the picture alone. So we could make a new game for them.

## Is the model right?

We wrote it from the timing part of Midway's circuit diagram: a slow model, gate by gate, and a fast one for the search. What they were compared with:

| compared with | result |
|---|---|
| a copy of the Z80 processor made by others from photographs of the chip | every pin the same at every half clock, in 330 pictures around the bug. The wait signal came from our model |
| two well-known tests of the Z80's instructions, zexdoc and zexall | all passed |
| the Pac-Man core of the MiSTer project, made by others | **as published it does not match.** Three operations of its processor have other lengths than in Zilog's manual and in the copy of the chip. With these three corrected it matches, at the bug and in the first 906 pictures |
| our two models with each other | equal from power-on until after the bug: 277 million instructions |

None of these is a real board. [The details](DETAILS.md#what-the-model-was-compared-with) say what each of them can and cannot show.

## What could still go wrong on a real board

- **A byte that the diagram does not tell.** When a ghost goes through the tunnel, the program reads an address where no memory answers. If exactly the value 1B (hexadecimal) comes back, the ghost stays slow a little longer. Our game keeps ghosts out of the tunnel while it is played, but 115 such reads are left in the short films between levels before the bug, and a single 1B among them loses the gain.
  In nine films of machines Pac-Man eats the ghosts of the attract mode where the model says for "never 1B", and not where it says for "always 1B". A rare 1B cannot be ruled out. For "always 1B" there is a second recording, B, with the same score.
- **A custom chip.** Namco's boards use a chip of their own, number 285, to share the memory. We read the diagram of Midway's replacement for it, and assume that both do the same.
- **Other boards.** We did not study the diagrams of Namco's own boards, or of copies.

## If you have a board

You would need a small replayer that holds the coin switch, start button and joystick, and changes them once per picture, stepped by the vertical sync of the video signal.

1. **Look at the attract mode.** Pac-Man eats four ghosts there. If all four are eaten in view and evenly spaced, as in the films we saw, take recording A. If the gaps are large and the last one is off the right edge, take B.
2. **Set the switches** as they came from the factory: 1 coin 1 credit, 3 lives, bonus life at 10,000, normal difficulty.
3. **Hit the coin.** Count pictures from the end of the reset. In the model A works with the coin in picture 725, 726 or 727, B with 761 or 762.
4. **Better: let the replayer wait for each level** and begin its joystick moves when READY! disappears. Then the coin works at more times, about 1 in 20, so you can also just keep trying.
5. **Film the score on level 9**, about 15 minutes after the reset. 140,040 means that the bug works on your board. 130,240 means that the timing was off, and that is worth knowing too.

[More for builders](DETAILS.md#for-a-replayer): the format, the best moment to change the inputs, and what happens with other coin times.

**We would like to hear about any try, also a failed one:** please open an issue in this repository.

## Could a person do it?

Not this game, but perhaps another route on level 9. We simulated one with 50 pushes of the joystick, one of them exact to a single picture, 1/60 of a second. For a player who has reached the level as planned, the wrong addition came in 1 to 3 of 100 tries. Reaching it as planned comes on top. For MAME there is [an easier route, with a practice kit](../pac-man-joystick/README.md); the kit does not have the board's waits.

## See it yourself

You need a C compiler and your own copy of the game, the ROM set `pacman`; it is not included. `ROMS` is the folder that holds `pacman.zip`.

```sh
sh check.sh ROMS          # A, the control and B, until after the bug: about 10 seconds
sh check.sh ROMS whole    # the three whole games: about 3 minutes
sh check.sh ROMS mame     # our best MAME game in this model, without and with the waits: about 2 minutes
sh check.sh ROMS gates    # the slow model beside the fast one, around the bug: about half a minute
```

Each check prints `OK` or `FAILED`. Tested on Debian under Windows (WSL); not tried on macOS.

## What was checked

| check | result |
|---|---|
| recording A, its control and B, whole, in the fast model, by the agent that made them, and by the agent that wrote this page with `check.sh whole` | 3,337,680, 3,327,880 and 3,337,680 |
| only the coin moved to picture 731, the joystick as in A, by the agent that wrote this page | the game goes wrong on level 1. Moved with the start of play it ends with 3,327,880 |
| one single 1B at each of the 115 reads before the bug, by two agents | no wrong addition in any of the 115 |
| A with "always 1B", and B with "never 1B" | both go wrong on level 3 |
| A with the joystick left alone for 5 seconds, shortly before the bug | no wrong addition, and `check.sh` prints `FAILED` |
| the slow model beside the fast one, power-on until after the bug, by the agent that made them, and again with the files here | equal |

## Limits

- **In a model only.** No real board was tried, we made no measurement on one, and no film that we know shows the bug.
- One published oscilloscope observation of Puck Man boards ([zzzaccaria.com](http://www.zzzaccaria.com/arcade/ArduinoMegaICT.htm)) agrees with our model that reads of the RAM meet WAIT while writes and ROM reads do not, but it gives read widths of "2, 3 or 5" without a unit; our model has reads of 2 or 3 processor clocks and nothing that matches the 5, so this neither confirms nor refutes our timing.
- No human record, no leaderboard entry, and not shown to be the highest possible score.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## Files

- [DETAILS.md](DETAILS.md): the comparisons, the tunnel byte, the films, and notes for a replayer
- [recordings](recordings): A, its control and B, two bytes for each picture, packed with gzip
- [play.c](play.c), `pm.h`, `z80.h`, `z80core.inc`: the fast model
- [gate](gate): the slow model of the gates and the program that compares the two
- [search](search/README.md): the programs that looked for the event and the levels, and further tests of the model

A project by jfulfo and Claude. jfulfo chose the direction and the game, supplied their own copy of it and made the decisions. Claude, an AI model by Anthropic working as several agents, read the diagram, wrote the models and the search, and made the games, the tests and this text. The project is independent: Anthropic and the makers of Pac-Man, MAME and MiSTer have nothing to do with it.
