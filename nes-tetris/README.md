# NES Tetris can be played for ever on our model of the console

**Status: PROVED (trusts compiler).** The proofs trust Lean's compiler as well as its kernel, because the large computations ran as compiled code. There are two theorems about the original cartridge:

- **From one exact power-on state** (RAM all 0, one clock position): [Statement.lean](Statement.lean). A second agent rebuilt it from a fresh copy of the sources and its own copy of the movie: all 39 parts accepted, the same theorem file, the same axioms.
- **From every power-on state of the model but those with one pattern in the RAM:** [StatementAll.lean](StatementAll.lean). The buttons depend on the start. A second agent rebuilt it from a clean copy of the source project, with the generated tables of the first build: all 82 parts accepted, the same axioms. The tables are hints, which Lean checks.

**Next to the claim:**

- **The start.** The first theorem names one start: all RAM is 0, the picture stands at dot -1 (one dot earlier than in the emulator Mesen), the cycle parity is 0, and the flag of the vertical blank is down. The emulator NesHawk starts there. The second covers all
  89,342 dots of the picture, both parities, both values of the flag and every content of the RAM, unless the bytes `750` to `754` hold the mark 12 34 56 78 9A, by which the game knows that the console was only reset. **For each start other buttons may be needed**, and a player cannot see
  the start of a console. Both theorems use whole dots (a real console has quarter dots) and fixed values for registers, video memory, sprites and cartridge registers.
- **No real console was tried**, and that matters here. The model is an assumption, supported by the tests below. There is a known case in which an emulator was not enough: quad8 made a game of this cartridge that passes level 255 in the
  emulator FCEUX, and when Vi Grey played the same inputs on a console, it crashed on level 160 ([biggiemac42, 2024](https://biggieblog.com/looking-beyond-the-nes-tetris-game-crash/)). The crash depends on single processor cycles.
- **One rule of the hardware is a decision**, and such crashes show why it matters. When the processor has just taken a branch inside a page, an interrupt from the picture unit comes one instruction later. A simulation of the
  6502's transistors (visual6502.org) does this, the wording of the NESdev wiki agrees, and so does NesHawk. Mesen 2.1.1 does not (nor does MesenCE, by its source code, which we only read). The simulation is of the 6502, not of the console's own chip, and it is not a measurement.
- **The Lean compiler is trusted** for 40 finite computations of the first theorem, the SHA-1 of the program and the replay of 55,416,668 pictures in 39 parts, and for the 82 parts of the second. Each stands in the list of axioms with the words `native_decide`. Lean's kernel checked everything else.

**It also runs on [ratnes](https://github.com/mikolalysenko/ratnes)**, the NES project of Mikola Lysenko: the whole movie, 55,416,668 pictures, plays to the end on its small emulator `tools/clocked` without help, and the loop closes there but for a timer that the game never starts. That took about 76 minutes, some 200 times faster than real time. We did not run the formal model of ratnes, which is written in Rattle. The details are [below](#what-was-tested).

**The idea of such a loop was proposed in 2013** (csense, Kitaru). We found no earlier one that was carried out on the unmodified game, with the complete state of the machine coming back (searches of 24 and 26 December 2026). Others passed level 255 on the
unmodified game before us, one of them five times in one game with the level and the row counter back at the values of a new game. See [Earlier work](#earlier-work).

**Statement** (the first theorem; one page). Take the original NES cartridge of Tetris (Nintendo, USA) in our model of the console, switched on in the state above. There is an endless
sequence of button presses with which the game

1. never does anything that the model does not cover,
2. from some point on is always in play, and the curtain that ends a game never falls,
3. completes rows again and again, and
4. never stops.

"The cartridge" is the 32,768-byte program with SHA-1 `3ef4b8d6c668c0de0cfdf508dd28e2ad8de9a2e9`. The [paper](paper.pdf) explains the proof.

**The sequence is explicit**, although the theorem only says that one exists. [movies/nes-tetris-loop.bin.gz](movies/) has one byte of buttons for each picture. Its first 1,677,148 pictures are played once, the next 53,739,520
again and again. At 60.1 pictures a second that is about 8 hours and then 10.3 days for each lap. A lap has 563,200 rows and 1,408,000 pieces. That the proof uses exactly this movie is compared by `tools/unpack.py`; it is not part of
the theorem.

## More limits

- From another clock position the buttons of the first theorem need not loop; the second theorem uses others. In a sample of 2,296 positions (with an older movie and the other interrupt rule, leaving out up to two pictures of waiting where needed) the game went on in the same way from all
  but 78, but in 48 different complete states, and 24 of them were still different after 400,000 pictures.
- **The margin is small.** On the high levels the game crashes if an interrupt comes at a bad moment. A scan of every picture of this movie found the smallest margin at **5 processor cycles**: in 4 pictures, all on level 255. In 63 pictures it is below 8, all
  on level 255 but one on level 253. On all other levels it is at least 10. All this holds from the movie's own start. Each value is the worst over both branch rules, both parities of the sprite copy and all dot positions, which were switched at each of the 206,101 critical interrupts. Other starts were not measured for this movie. The theorems and the replays do not depend on margins, but a console that deviates from the model by 5 cycles at such a moment could crash.
- Five details of the timing were set to agree with Mesen, so for them Mesen is the source and not a witness.
- "In play", "curtain" and "rows completed" are three bytes of the game's RAM. What they mean was observed, not proved.
- Picture and sound are not part of the claim. The noise channel may sound different from lap to lap.
- The movie was made by a program. Nobody can play it by hand.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## The rule of Mesen

The first loop was found and proved for the other interrupt rule, that of Mesen, from the start that Mesen uses (dot 0). That theorem was also built twice, and it is true for its model. Then the simulation of the transistors spoke
against the rule. With the rule of the simulation the first movie still plays a whole lap, but one byte of the state does not come back. So the last 44,000 pieces were searched again, and the new movie took its place here. The two movies
are the same for the first 53,662,280 pictures. The old one is not in this repository.

## Every start

One movie does not close from all starts, but the starts fall together quickly:

1. After one picture without buttons there are 350 states, whatever the RAM holds. 552 of the 357,368 starts use the RAM earlier; they are followed case by case.
2. The game compares five bytes of the RAM with the mark and stops at the first difference. That makes 5 x 255 cases for each of the 350 states. After 10 pictures 90 states are left.
3. For each of the 90 there is a walk through the menus, about nine minutes long, that ends in the complete state of the movie at its picture 400. From there the movie goes on.

Lean checks all of this, and replays the movie once more with the RAM bytes `755` to `7FF`, which the game never uses, marked as unknown. The two tables and the walks are in [starts/](starts/). We made them by running the game and searching with our emulator. They hold numbers of starts and button
presses, no bytes of the ROM, and Lean trusts none of them. `sh tools/make_starts.sh` makes them again from your ROM.

| file | SHA-256 |
|---|---|
| `starts/states1.txt`, 350 lines | `f05912288a6ca0dc02158301756b13d874a16bf1a47acb02699a22850bdbbc2a` |
| `starts/states2.txt`, 90 lines | `e6a5f550e9647ecd1e9afe0547dfa7e584c2ff347f00462dd265f911312cde01` |
| `starts/walks.tar.gz`, 90 walks and 115 pictures of the movie | `d3e3017e8337b51ceab1609239a86b756a9cc3a0137023862972565b9518a490` |

Controls: a walk with one run of buttons a picture longer, or the walk of another start, is refused; without the needed part of a table the check is refused too. These controls are the author's and were not repeated.

**With the mark in place nothing is proved.** The game then keeps its old list of high scores. In a test with the first movie and three contents of the RAM, 300,000 pictures each, the pieces and the board were the same, but the complete state was not.

## Why it is long

Nothing in this game stops counting except the score. The rows, the level, seven counters of pieces and four counters of clears all wrap around, and all must come back together. By our count this
takes at least 563,200 rows. On the way the level passes 255 and goes back to 0, 160 times in each lap.

It is also dangerous. At high levels the work for a landed piece no longer fits into one picture. If the interrupt then comes inside the routine that jumps through tables, the game jumps to a wrong address. The
planner tried each risky landing on an emulator first and left out those with small margins.

## Check it

You need [elan](https://github.com/leanprover/elan), which installs the right Lean by itself. You also need `g++` and Python 3.

```sh
cp YOUR_DUMP rom/tetris.nes
sh check.sh          # or, with 4 parts at a time: JOBS=4 sh check.sh
```

The script checks the SHA-1 of your ROM and the hash of the movie, and deletes old results. Our emulator then plays the movie once and writes down the state of the machine at 924 places, which cuts the run into
pieces. The states are only hints: Lean replays each piece from its state and must arrive at exactly the next one, and a wrong hint makes the check fail. Then the script builds the 39 parts and the theorem, and
compares statement and axioms with [checks/Report.expected](checks/Report.expected).

A third agent ran this script to its end, from a clean clone of this repository with its own copy of the ROM and `JOBS=4`: all 39 parts accepted, statement and axioms as published. It took 38 minutes on a busy PC, about 28 of them until the movie had been played in our emulator.
Before that, a second agent had built the theorem from the source project. The files in `NesLean/` and `tools/` here are byte for byte the ones of that build. The parts and data files that the script made are the same as there too, except for the name `Tetris` in place of `TetrisRule1`.
[Statement.lean](Statement.lean), with this name changed, was compiled against that build, and gave the published statement and axioms.

**The theorem about all starts** needs more time: afterwards run

```sh
sh check_all_starts.sh
```

It builds 82 more parts, about four hours with four threads in the source project. A third agent ran it after `check.sh` in the same clean clone: all 82 parts accepted, and the statement and the axioms are the published ones. It took 2 h 43 min on a busy PC, first with four parts at a time and then, after a new start, with two; finished parts are kept.

Afterwards `local/` and `.lake/` contain bytes of your ROM: do not share these folders.

## What was tested

This movie:

| check | result |
|---|---|
| replay from power-on by a separate program of the author's, which knows nothing of the search | 55,416,668 pictures; state at the start and the end of the lap: 0 of 4,460 bytes different; all 256 levels seen |
| the same replay cut into 924 pieces, with a program of another agent | all 923 joins equal |
| control for the theorem: one button press removed near the end of the movie (picture 53,900,016) | parts 35 and 36, before it, are accepted; parts 37 and 38 are refused; no theorem |
| interrupts that a read of the status register in the same moment cancels, the case in which the rules are least certain | 0 in the whole movie |

The model:

| check | result |
|---|---|
| processor of the model against the published SingleStepTests, set nes6502 | 1,500,000 tests, 0 mismatches |
| the Lean model with Mesen's interrupt rule against Mesen 2.1.1, a movie of 320,000 pictures, from level 18 to 255, through the wrap to level 0 and on to level 11 | 319,995 interrupts, 0 differences in time, place, stack pointer and RAM |
| this movie in NesHawk (BizHawk 2.11.1), from its own power-on without help | the first 310,000 pictures, from level 18 to 255, through the wrap to level 0 and on to level 4: the RAM is equal at 310 of 310 moments, one in every 1,000 pictures |
| this movie in the small emulator `tools/clocked` of [ratnes](https://github.com/mikolalysenko/ratnes) (commit 1975c9a7), from six start phases | the first 312,000 pictures in each. All six get from level 18 to 255, through the wrap to level 0 and on to level 5. In two the RAM is equal at 312 of 312 moments; in two it is different at one moment (picture 144,000) and equal later. In the last two it is different at 14 and 15 moments, and **still different at the end of the run** (from picture 300,000 on). Where we looked, at most 4 bytes of the stack were different and nothing else |
| the whole movie, 55,416,668 pictures, in the same emulator, from two power-on phases (picture chip 1 or 2 dots further ahead of the processor, first cycle a read cycle, RAM all 0) | plays to the end. Where the loop begins and ends, 2,142 of the 2,144 bytes of the emulator's state are equal; the other 2 belong to a timer of the sample channel, which the game never starts. Compared with our emulator every 1,000 pictures, the RAM is equal at 55,370 of 55,416 moments; at the other 46, the same in both runs, the two programs look at the RAM at slightly different moments while the game is still working: each time the other RAM is, byte for byte, our own RAM 5 to 113 processor cycles later in the same picture |
| the same with one press removed at picture 53,900,017 (a control) | 367 bytes differ and the game is over at the end |
| our C++ emulator with the rule of this theorem against NesHawk (BizHawk 2.11.1), from power-on without help | the same address at each of 19,986 interrupts in 19,990 pictures; the same in eight pieces of 2,490 pictures at levels 15 to 235, started from states that we put in |
| the first movie on the compiled Lean model, with one button press changed, 119 cases | 117 end the game or do not come back to the same state; 2 are harmless |
| one byte of the buttons, or one bit of a hint, changed in a trial movie | the part is refused |

NesHawk and `tools/clocked` are the work of others. We thank the authors of ratnes for theirs. They compare it with their own model and call it untrusted; we set the mapper byte of our file to 0 for it. For the processor this changes nothing: over all 55,416,668 pictures our emulator found no moment (0 in 110,426,195 register changes)
at which the cartridge maps the program otherwise than straight through. The emulator has no MMC1 board, the one in the cartridge.
Its state holds processor, RAM and timing, not the memory of the picture. The two long runs start at one place in the picture; they are no sample of all starts. In NesHawk only the first 0.6% of the movie were played without help. A replay of the whole length there was cut into 925 pieces that start from states with the memory of our emulator. It was stopped before the end: **221 pieces joined, three were refused, 701 were not run.** The three
were refused in one field each, a step counter of the sound chip that the game cannot read and that was missing in the list of free fields. We did not change the list afterwards, so they count as refused.

## A short movie for a console

Status: **TESTED** in emulators only. **Nothing was run on a real console.**

[movies/nes-tetris-console.bin.gz](movies/) has 304,547 pictures, about 84 minutes. It starts on level 18, goes up to level 255 and through the wrap to level 0, and ends on level 1. So it plays 240 of the 256 levels; levels 2 to 17 do not come. It is no loop. It was planned for wide margins, for anyone who wants to try it on a console with a device at the controller port. The game reads the
controller twice in each picture, so such a device must count these reads.

| check | result |
|---|---|
| in our emulator, with a model of such a device, from random power-on states, half of them under each interrupt rule | 320 of 320 runs passed. They have 297 different start positions; some repeat. The RAM was random in 200 runs and filled with patterns in 120 |
| smallest margin, the whole movie from each start | **9 to 12 cycles, depending on the start**; 16 starts measured (4 neighbouring dots, 2 parities, 2 interrupt rules). The 9 is one picture on level 255. Four more starts, in the middle of the picture, could not be measured |
| Mesen 2.1.1, from its own power-on without help | the same board, level, rows and pieces at all 8,286 pieces, no crash |
| NesHawk, from its own power-on without help | the RAM is equal at 303 of 304 moments; at the other one it is our own RAM 110 cycles later |
| the small emulator `tools/clocked` of ratnes (commit 1975c9a7, mapper byte 0), from six start phases without help, RAM all 0; by a second agent | all six play all 304,547 pictures, highest level 255, one wrap, still in play at the end; about 25 seconds each. They give three different runs. For each of the three there is a start of ours with equal RAM at 303 of 304 moments, one in every 1,000 pictures. The other moment is picture 297,000, the same as with NesHawk, and there the RAM is again our own 110 cycles later. Against other starts of ours 295 to 302 moments are equal, because the runs from different starts are not all the same |
| the same with one press removed at picture 200,007 (a control) | the game is over on level 219 |

The tests in the other rows are the author's and were not repeated by a second agent.

## Files

`NesLean/` the model and the proofs that do not depend on the ROM; `Machine.lean` is the console. `NesLean/Starts.lean` is the part for all starts. `tools/` cuts the movie, writes the Lean files of the replay and makes the tables in `starts/`. `emulator/` is our C++
emulator, which found the movie together with the programs in [search](search/README.md). `tests/` the comparisons; they need published test files and traces that are not included.

## Earlier work

**The idea.** On 1 May 2013 [csense proposed on Hacker News](https://news.ycombinator.com/item?id=5641572) to search, with an emulator, for inputs on the NES version that clear all pieces and bring the random generator back to its first
state, so that they can be repeated for ever. [Kitaru answered](https://news.ycombinator.com/item?id=5648001) a day later what must match (the shift register of the random generator, the piece before, the count of pieces) and named the bugs at high
levels as the obstacle. Nobody there did it.

**Others passed level 255 before us:**

- **The nearest earlier work** is by happymimimix, [NES-Tetris-Perfect-Rebirth-TAS](https://github.com/happymimimix/NES-Tetris-Perfect-Rebirth-TAS) (May 2024): a tool-assisted game on the unmodified ROM in FCEUX. According to its README it goes through **five complete wraps of the level** in 2,013,666 pictures, avoids the
  crashes by adjustments made by hand, and brings the level back to 0 with the row counter at a multiple of 17,600, so that there is "barely any difference" to a new game. It ends with a crash on purpose at level 255. So several wraps on the
  unmodified game, and level and rows that come back together, are not ours. The README does not speak of the complete state of the machine, of endless play or of a proof.
- **quad8** made a tool-assisted game in FCEUX that goes through the wrap from level 255 to 0, with the crash left in the game. [biggiemac42's article](https://biggieblog.com/looking-beyond-the-nes-tetris-game-crash/) of 4 January 2024
  describes it, without a year, and says that the channel with the video was deleted. It also mentions a tool-assisted run by De Martian that ended at the wrap. The same article tells of the attempt on a console, see the top of this page.
- **Bill Grieser** of Antithesis describes in [My quest to see all of Tetris](https://antithesis.com/blog/2026/tetris-quest/), 2 July 2026, how a guided random search over inputs with saved states took the unmodified NTSC game, the same program as ours by its MD5, from the start through level 255 to level 0 in FCEUX. It also
  reached the highest score that the game shows, 999,999. Input files and videos are published. The page speaks of no other emulator and no console, and of no state that comes back and no proof.
- **Adrien Wu's** bot BetaTetris went through the wrap on the original game in [January 2024](https://www.youtube.com/watch?v=yBOfsnBQ5i0), with a way to avoid the crashes.
- **By hand:** in October 2024 Michael Artiaga ("dogplayingtetris") played through the wrap. According to [Popular Science](https://www.popsci.com/technology/tetris-rebirth/) that was on a modified version of the game which does not crash.
- **Orcacle**, [AndreKalberer/nes-tetris-ai](https://github.com/AndreKalberer/nes-tetris-ai) (MIT licence, 2026), is a bot for the unmodified game that uses controller input only. Its games are played again from the recorded inputs in MesenCE
  2.2.1. According to its README, 20 games of a survival bot reach level 255, and one goes on through the wrap and reaches 255 a second time, with 6,651 rows. A bot for points makes about 101 million points from level 18 to 255, counted
  beyond the 999,999 at which the game stops. A later results file in the same repository, of 7 December 2026, lists a much longer game: 85 laps of the level and 301,932 rows in 26,427,842 pictures, about five days, until the bot lost; the file says that the check by replay was skipped for it. The project claims neither endless play nor a proof, and it says that no console was used. The difference: Orcacle plays the pieces that come; ours is one fixed list of buttons for one start, closed into a
  loop and proved.

**An AI without the crash:** [meatfighter.com](https://meatfighter.com/nintendotetrisai/) describes one from 2014, with the crash switched off by a script. According to biggiemac42's article its author expects about 1.15 billion rows before it loses. The page also proposes an endless demo in which the program sets the random generator back from outside.

**The crash** was studied by players before us, above all by HydrantDude, whose table "Crash Theory" gives the odds of a crash by the number of cycles. biggiemac42's article describes which levels are at risk (from 155 to 173 and from 247 to 255) and how a push of Down or a press of Select avoids a crash. The practice
cartridge [TetrisGYM](https://github.com/kirjavascript/TetrisGYM) has a model of it ([crash.asm](https://github.com/kirjavascript/TetrisGYM/blob/master/src/modes/crash.asm)) which names Hydrant's work as its source, and negative-seven's
[page on the bugs of the game](https://negative-seven.github.io/tetris_explained) explains it. We name these as earlier work. Our notes do not mention that we used them.

**Is endless Tetris not impossible?** Heidi Burgiel showed in 1997 that with truly random pieces every game ends. That is no contradiction: the console only imitates randomness, its pieces follow from the state of the machine and the buttons, and our buttons lead it round in a circle in which the bad sequences never come.

**Hardware facts** come from the NESdev wiki, the SingleStepTests, Mesen, NesHawk and visual6502.org; [SPEC.md](SPEC.md) names the source of each. [nes-lean](https://github.com/Beneficial-AI-Foundation/nes-lean) is another NES project in Lean.
No code was taken from it.
