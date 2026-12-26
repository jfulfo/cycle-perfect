# How we know that our models are right

**The scores and the full games need no model.** Pac-Man, Tempest, the 3,002,800 points on the first screen of Donkey Kong and Pole Position were played in stock MAME, and Punch-Out!! in BizHawk: emulators that other people wrote, not changed by us. Our own programs only found the button presses. If one of them were wrong, the recording would simply fail there. One game is different and says so: [the Pac-Man game for a real board](pac-man-board/README.md) was played in our own model of the board.

**The proofs, the full search, and the results that say "our model" are about models that we wrote.** Each model was compared with emulators, published processor tests or both, and the second table says how much was compared and what was found. Such a comparison is a test, not a proof.

All numbers here come from the pages and papers of the results; the links lead to the place.

## Played in emulators of other people

| result | the claim runs in | our program, compared with it | how much | differences, and what became of them | not covered |
|---|---|---|---|---|---|
| [Pac-Man, 3,379,260 points](pac-man/README.md#what-was-checked) | **stock MAME 0.289, no model of ours.** The whole game was played there by two agents with separate scripts | our emulator, with MAME ([paper](pac-man/paper.pdf)) | 5.5 million processor cycles; 20,000 frames of random play | none: no drift, and every write to the score in the same cycle | a real board, which probably has waits that MAME leaves out |
| [Pac-Man, a perfect game in 3:08:31](pac-man-fastest/README.md#what-was-checked) | **stock MAME 0.289, no model of ours.** Three agents played the whole game there | our model of a board of the game, with our emulator | 1,370,497 random frames of level 22 | none | a real board |
| [Pac-Man, 3,337,380 points](pac-man-joystick/README.md#what-was-checked) | **stock MAME 0.289, no model of ours.** Two agents played the whole game there | our emulator, with MAME | the whole game and its control: the same scores | none. How often the bug comes on this route was counted in our emulator only | a real board |
| [Tempest, a program of our own](tempest/README.md#what-was-checked) | **stock MAME 0.289, no model of ours.** Three agents played the recordings there | our emulator, with MAME | five recordings, 218,949 frames: a checksum of work memory and display memory on every frame | none. It lacks the instruction A7, the first of the nine spikes, so it was used only up to the moment when they run; the search from there on was made in MAME | a real board and its processor |
| [Donkey Kong, 3,002,800 points](donkey-kong-score/README.md#what-was-checked) | **stock MAME 0.289, no model of ours.** Three agents played the whole game there | our emulator, with MAME | the whole game, 645,514 frames: a hash of work memory and screen memory at every interrupt | none | a real board, whose timing may differ a little |
| [Donkey Kong, seven rivets on 22-6](donkey-kong-22-6/README.md#what-was-checked) | **stock MAME 0.289, no model of ours** | our emulator, with MAME | 239,843 snapshots of the RAM, the whole game | none | in BizHawk 2.11.1 the same inputs fail on the first screen; a real board |
| [Pole Position, 68,612.28 points](pole-position/README.md#what-was-checked) | **stock MAME 0.289** plays the game; the points are the correct sum of its awards | our model of car and traffic, with MAME | all 11,001 ticks of the qualifying lap and the race | none in the race. MAME adds some decimal numbers wrongly, by 236.32 points here ([why](pole-position/README.md#why-mame-shows-another-number)) | a real board |
| [Punch-Out!!, the whole game](punch-out/README.md#what-was-tested) | **BizHawk 2.11.1 with its core NesHawk, no model of ours** | our emulator, with BizHawk | all 14 fights | none: every last knockdown on the same picture | a real console |
| [NES Tetris, a movie of 84 minutes](nes-tetris/README.md#a-short-movie-for-a-console) | our emulator, **Mesen 2.1.1, NesHawk** and `tools/clocked` of ratnes | our emulator, with those three | 8,286 pieces in Mesen; the RAM at 304 moments in NesHawk and in ratnes | at one of the 304 moments the RAM is our own of 110 cycles later | a real console |

## Proved or searched in our own models

| result | the claim runs in | the model was compared with | how much | differences, and what became of them | not covered |
|---|---|---|---|---|---|
| [Dragster, no legal race under 5.57](dragster/README.md#tests) | our model in Lean | SingleStepTests | 1,510,000 tests | none | bus activity |
| | | the emulator Stella | 3,401,904 frames, all RAM and registers | 304 frames, all traced to one wrong entry in our record of the inputs; with it corrected, none | a real console |
| | | MAME 0.289 | the best race | none: it shows 5.57 there too | |
| [Barnstorming](barnstorming/README.md#tests) | our model in Lean, with tables of contacts | SingleStepTests | 1,510,000 tests | none | |
| | | Stella | every entry of the contact tables, 211,152 and 927,288; 800,365 frames of random play | none in the final tables. The two emulators disagreed once, about the far edge of the barn, and we followed Stella; the bounds did not change ([paper](barnstorming/paper.pdf)) | contacts on a real console |
| | | BizHawk 2.11.1 | three whole movies | none: the same finish frames | |
| [Game Boy Tetris](gameboy-tetris/README.md#tests) | our model in Lean | SingleStepTests | 500,000 tests | none | the bus trace of the HALT tests |
| | | mooneye and gbmicrotest | 75 and 508 tests | 65 and 457 pass. Of the other ten of mooneye nine are for other consoles and one needs cartridge RAM. Of gbmicrotest 23 fail, 18 of them because they need the window, and 28 give no result | a real Game Boy |
| | | the emulator SameBoy | 200 random starts; 153 laps from the documented start; 3 laps in SameBoy as shipped | the movie alone fails in SameBoy as shipped, which starts at another moment; with the opening for that start it works, as the theorem says | |
| [Donkey Kong, 22-6 cannot be completed](donkey-kong-22-6/README.md#tests) | our model in Lean; what the enemies and random numbers do is left open, so it needs no exact timing | SingleStepTests | 1,046,000 tests, all instructions that the proof meets | none | |
| | | MAME 0.289 and our emulator | 679 recorded starts of the screen; 3,000 random plays and 7 movies against the tables | none | that every start of the game is of this kind is tested, not proved |
| [Pac-Man, 3,337,680 points on our model of the real board](pac-man-board/README.md#is-the-model-right) | our fast model of the board, with the waits of Midway's circuit diagram | our model of the gates in that diagram | 54,400 pictures, 277 million instructions, from power-on until after the bug | none | no: both are ours, and neither can find a mistake in the diagram |
| | | the transistors of a Z80, taken by others from photographs of the chip (perfectz80) | 330 pictures around the bug and 330 of its control | none: every pin the same at every half clock | the wait signal, which came from our model |
| | | the Pac-Man core of MiSTer | about 21 pictures around the bug and around its control, and 906 from power-on | **as published it does not match**: three operations of its processor have other lengths than in Zilog's manual. With these corrected none, but for one byte in one snapshot | it was probably made from the same diagrams |
| | | **films of nine machines** in the attract mode, and the whole demo game in four of them | places of the figures, to 1 to 4 pixels; lengths, to about 0.05 seconds | none, if a read without memory never gives 1B | the waits and the bug itself; no board was measured |
| [Donkey Kong, the first screen for ever](donkey-kong-score/README.md#the-board-and-our-model) | our model of the board, after Nintendo's circuit drawing | **a real board**, by a published measurement | the drawing of the first screen | none: three frames, and five girders at the right side after the first | two clocks that cannot be read from paper; they change the picture nowhere |
| | | the program that found the round, which shares no code with the model; its Z80 agreed with MAME in the whole game with 3,002,800 points | 1,082,291 frames, work memory and video memory | none | |
| [The same in a simpler model](donkey-kong-score/README.md#the-proof-is-for-a-simpler-model-only) | our model in Lean, without the waits of the board | the model of the row above, set to the same simple rules | 919,816 frames, work memory and video memory | none | it leaves the waits out, so it is not the real board |
| [NES Tetris for ever](nes-tetris/README.md#what-was-tested) | our model in Lean | SingleStepTests | 1,500,000 tests | none | |
| | | Mesen 2.1.1 | 319,995 interrupts in 320,000 pictures | none, with Mesen's rule for an interrupt after a taken branch. The theorem uses the other rule, that of NesHawk and of a simulation of the 6502's transistors | which rule the console's own chip follows |
| | | NesHawk | the RAM at 310 moments in 310,000 pictures, without help; 19,986 interrupts | none. A replay in pieces was stopped: 221 pieces joined, three were refused, each in a step counter of the sound chip that the game cannot read, and 701 were not run | the whole movie in NesHawk |
| | | `tools/clocked` of [ratnes](https://github.com/mikolalysenko/ratnes) | the whole movie, 55,416,668 pictures, the RAM at 55,416 moments | equal at 55,370; at the other 46 it is our own RAM 5 to 113 cycles later in the same picture | |
| [Punch-Out!!, the fight against Tyson](punch-out-tyson/MISTAKES_AND_CHECKS.md) | our model, which runs the game's own code and allows more than the game | a full emulator written by a second agent | 23,006 fights, 56,570,832 pictures | no situation and no hit that the model lacks. Before that, a second agent found two mistakes and a gap; they were corrected and the search was run again, with the same answer | the model and our rules for equal situations are not proved |

## What else stands behind them

- **Processor tests made by others.** [SingleStepTests](https://github.com/SingleStepTests) gives, for each instruction, thousands of random states before and after it. The processors of our models for Dragster, Barnstorming, Game Boy Tetris, Donkey Kong 22-6 and NES Tetris passed every test of the instructions that they have. For the two models of the first screen of Donkey Kong we have no such test.
- **Controls that must fail.** A check that accepts everything is worth nothing. So we changed movies, tables, starts and bytes of the ROM on purpose: [Dragster](dragster/README.md#tests), [Game Boy Tetris](gameboy-tetris/README.md#tests), [Donkey Kong 22-6](donkey-kong-22-6/README.md#tests), [NES Tetris](nes-tetris/README.md#what-was-tested), and the [nine controls of Pac-Man](pac-man/README.md#what-was-checked), which lose the wrong additions one after the other. Where a change made no difference, the page says so.
- **A second agent.** The recordings were played again, and the proofs built again, by an agent that had not made them. All of these agents are Claude, so they may share a mistake; the emulators and tests of other people do not have this fault.
- **No console or arcade board was used by us.** The only comparisons with real machines are the published measurement of a Donkey Kong board and the films of Pac-Man machines in the table.

What was wrong on the way is in [history.md](history.md).
