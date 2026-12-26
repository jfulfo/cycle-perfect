# Barnstorming: how early can game 1 be finished?

**Not before movie frame 912, and not with a movie of 833 frames or fewer.** Both limits are reached.

**Status: PROVED (kernel only)**, about a model and under the assumptions below. Lean's kernel checked every step, including the SHA-1 of the cartridge. Only Lean's three standard
axioms are used; no `sorry`, no `native_decide`, no Mathlib.

**Statement** ([Statement.lean](Statement.lean), one page). Atari 2600 Barnstorming, game 1, switched on with any contents of RAM and registers, in our console model. Whatever is pressed:

1. the game is not finished before movie frame 912, and
2. a movie of 833 frames or fewer never finishes it, however long one waits after its end.

Both values are reached, by two different movies: [igt912](runs/igt912.txt) finishes in frame 912, [short913](runs/short913.txt) is 834 frames long.

**Assumed**, and part of the statement:

- **Contacts between plane and objects.** At the four places per picture where the game looks at the picture chip's collision latches, they say what our contact tables say. The tables come from
  our emulator. Every entry was compared with Stella, none with a real console.
- **Keys hold still within a frame** (joystick, switches, fire button).
- **Reset is not pressed in frame 0, and Select is never pressed.**
- **The processor is in step with the start of each picture line**, as it is in both emulators.

Everything else that a chip answers may be anything at any time. "The cartridge" is the 4,096-byte file with SHA-1 `372663097b419ced64f44ef743fe8d0af4317f46`.

## What the new movies gain

They start from the [published tool-assisted run](https://tasvideos.org/7518S) by **ShesChardcore and MrWint** and use no trick that this run does not use. Its authors do not claim that it is the best possible; [another file](https://tasvideos.org/UserFiles/Game/1877) by ShesChardcore has 870 frames and a slower clock.

| | movie length (end of input) | finish frame | clock in the game |
|---|---|---|---|
| published run | 872 frames, 14.55 s | 914 | 0:15.22 |
| `short913` | **834 frames**, 13.92 s | 913 | 0:15.21 |
| `igt912` | 867 frames, 14.47 s | **912** | **0:15.19** |

**The game itself is finished only 1 or 2 frames sooner, 0.02 to 0.03 seconds.** The 38 frames are input length: the player stops pressing buttons 38 frames earlier, and the plane
coasts through the last barn, as it does in the published run. No single movie has both best values; that comes from the search (SEARCHED) and is not in the theorem.

## Limits first

- **No real console was used.** The contacts, on which everything rests, are those of two emulators.
- **The bound of 834 rests on one pixel.** If the edge of the barn were touched one picture line lower than in the tables, 833 frames might be enough.
- **A key that changes in the middle of a frame is outside the statement.** According to Omnigamer (2017) the game reads the button three times in a frame, so on a console this could matter. Movies for emulators set the keys once per frame.
- The theorem speaks of processor and RAM. It has no beam and no time: that its frames are the movie frames of an emulator is tested, not proved.
- It says that every run that has taken all frames of `igt912` or `short913` is finished. That there is such a run was shown by carrying it out, not by a theorem. The theorems `machine_runs` and
  `boot_runs` do say that the program never gets stuck on the way.
- With Reset in frame 0, which some emulators accept, everything shifts by one frame. BizHawk 2.11.1 does not read the keys of frame 0 for this game.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## Check it

You need [elan](https://github.com/leanprover/elan), which installs the right Lean by itself.

```sh
cp YOUR_DUMP rom/barnstorming.a26
sh check.sh            # 5 and 8 minutes in two runs here, with 3 threads and 2.1 GB, on a PC busy with other work
sh checks/tests.sh     # tests of the model, not part of the proof; 4 minutes
```

You also need a C compiler. The script checks your ROM's SHA-1, makes the contact tables from it in `local/`, compares their SHA-1 with ours, deletes old results, builds the theorem and compares
statement, assumptions and axioms with [checks/Report.expected](checks/Report.expected). **The tables are made from the ROM and are not in this repository**, only the program that makes them. Do not share
`.lake/`, `local/` or `rom/`. ROM and tables are declared to Lake as inputs, so a change of their contents causes a new check, also with a plain `lake build`. We tried it:
one changed byte in the ROM, and one in a part of the tables that the bounds need, are both refused. A changed entry that the bounds do not need could pass there; the SHA-1 in `check.sh` is for that.

Without a ROM, `lake build` proves the bounds for the written rules, for any tables with a few stated properties, and the soundness of the symbolic executor.

To watch the runs, open `runs/*.bk2` in BizHawk 2.11.1 with your own ROM.

## Files

| | |
|---|---|
| `Statement.lean` | the claim, to be read |
| `Cart/Code/Base.lean` | `Chips` and `Shows`: everything that is assumed |
| `Mach/Cpu.lean`, `Mach/Atari.lean` | the model of processor and memory: the part you trust |
| `Barn/Rules.lean` | the rules of the game, frame by frame; a stepping stone, not trusted |
| `Barn/` | the two bounds for the rules |
| `Mach/Sym.lean`, `SymSound.lean` | symbolic execution of machine code, proved sound; from [dragster](../dragster/) |
| `Cart/Code/` | the machine code follows the rules, and the main theorems (`Machine.lean`) |
| `Barn/Console.lean` | a second console with beam and sprites, used only by tests |
| `runs/` | our two movies: BizHawk movie, its input log, and a plain list |
| `tools/tables/` | the emulator and the program that makes the tables |
| `checks/`, `tools/` | tests and generators |

The searches that came before the proof are in [search](search/README.md). The proof replaces them.

## Tests

| what | result |
|---|---|
| SingleStepTests 6502, 151 documented opcodes, on the processor model of the theorems | 1,510,000 of 1,510,000 |
| contact tables against Stella, windmill and barn, every entry | 211,152 of 211,152 the same |
| contact tables against Stella, geese, every entry, rest of the picture at random | 927,288 of 927,288 the same |
| random play in Stella, our emulator and the fast model at once | 800,365 frames equal |
| **the assumption `Chips`, run as a program** at every instruction: three movies and 60 random games | no false case in 62,868 frames, 353,308,751 instructions |
| the function of the theorems, run on both movies from power-on | finishes in frames 912 and 913; 24 variables equal to the rules after every frame |
| the three movies in BizHawk 2.11.1 and in Stella | finish 914, 913, 912, as in the table above |

These numbers come from the source project's report. In Stella the first keys must wait until the game has started up (6 or more idle frames), because Stella starts a timer at random.
For this folder the theorem was built again from a clean copy. The function of the theorems was run on both movies again, with the same instruction counts, and the assumption `Chips`, the second console and the
rules were tested again on both movies and 6 random games (9,654 frames), without a false case. The comparisons with Stella and BizHawk and the SingleStepTests were not repeated here.

An earlier version of `Chips` was too strong: it did not cover some real consoles. See [history.md](../history.md).

## Earlier work

The tricks and the route are those of the run by ShesChardcore and MrWint; fluddowich, who found the trick at the barn roof again in 2018 ([perfectpacman.com](https://perfectpacman.com/2018/05/08/new-developments-on-barnstorming/)), Alyosha, who made an earlier run, and MrWint's [disassembly](https://github.com/MrWint/barnstorming) of 2018 prepared the way. Our movies improve that run by one or two frames with its own tricks. In 2002 players took all obstacles out of the game and still could not fly as fast in a straight line as a claimed record of 32.04 seconds, by [the same page](https://perfectpacman.com/2018/05/08/new-developments-on-barnstorming/); that is a test for play without the trick. We found no earlier proof of a limit
(searches of 24 and 26 December 2026). The best times of people for game 1 at [speedrun.com](https://www.speedrun.com/Barnstorming) are 32.62 seconds, and 28.27 in the category for glitches, both by SyeberJ. Our limit is far below them, so it does not contradict them. Notes from 2022 asked whether the last "down" inputs can be left out;
`short913` answers that. The processor model and the first version of the symbolic executor come from [dragster](../dragster/).
