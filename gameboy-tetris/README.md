# Game Boy Tetris can be played for ever, from every start-up state in a large set

**Status: PROVED (trusts compiler).** Everything was checked by Lean's kernel except six finite computations, among them the replay of 1,285,904 frames.
Those ran as compiled code, so you also trust the Lean compiler to have translated the checking programs correctly.

**Statement** ([Statement.lean](Statement.lean), one page). Take the original Game Boy cartridge of Tetris in our model of the console. For every start-up state in the
set below there is an endless sequence of button presses with which the game

1. never does anything that the model does not cover,
2. from some point on is never game over and never paused,
3. completes rows again and again, and
4. never stops.

"The cartridge" is the 32,768-byte file with SHA-1 `74591cc9501af93873f9a5d3eb12da12c0723bbc` (World, Rev 1).

**The start-up states** are all combinations of: the documented processor registers of the first units (DMG-0), of DMG-CPU A/B/C or of the Game Boy Pocket; any of the 65,536 divider values;
any of the 17,556 positions of the picture in the frame; and any contents of work RAM, high RAM, video RAM and sprite memory.

**The buttons depend on the start.** This is not one list that works on every console. For each start there is another opening: wait, press the game's own reset (A, B, Select and Start),
wait, press it again. After that all starts are alike and the same movie takes over.

**What `c` in the statement means.** The player's buttons change once per frame of 17,556 machine cycles, and `c` says where in the frame that happens: the first set of
buttons is held from the start, the second from 17,556 - `c` cycles later, then one per frame. `c` depends on the start too.

**The simple case** ([StatementSimple.lean](StatementSimple.lean)) is our first theorem: for one start, the documented one of DMG-CPU A/B/C, the movie in this folder is such a list by itself, without resets.

The [paper](paper.pdf) explains the rest in seven pages.

## Limits first

- It is a theorem about a **model**. [SPEC.md](SPEC.md) says what the model is and where each fact comes from. No real Game Boy was used.
- **Not covered:** Super Game Boy, Game Boy Color and Advance; a start with other than the documented values in the remaining hardware registers; a console that skips or changes the boot
  program; dirty contacts; picture positions finer than one machine cycle; differences between single units.
- The set is a definition of ours, and much larger than what is known to occur: published tests show one divider value and one picture position for each boot program.
- Nobody can see the divider. The theorem says that the right buttons exist, not that a person could find them at the machine.
- Sound is not modelled. The proof includes that the program never reads a sound register in these runs.
- "Game over", "paused" and "rows completed" are three bytes of the game's RAM. What they mean was observed, not proved.
- The movie **alone** does not work in SameBoy as shipped, whose boot program hands over at another moment (game over at frame 759). With the two resets for that start it does.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## Check it

You need [elan](https://github.com/leanprover/elan), which installs the right Lean by itself.

```sh
cp YOUR_DUMP rom/tetris.gb
sh check.sh            # both theorems
sh check.sh simple     # only the simple case, one start and one list of buttons
```

| command | elapsed | processor time |
|---|---|---|
| `sh check.sh`, two runs | 6 min 38 s and 7 min 55 s | 59 and 56 min |
| `sh check.sh simple` | 1 min 48 s | 1 min 48 s, one core |
| `sh check.sh pieces` | 1 min 48 s, of which the check itself is 15 s | 3 min 35 s |

Measured on 24 December 2026 on a desktop PC with 24 hardware threads that was busy with other work (load average 15 to 30), at low priority and with `LEAN_NUM_THREADS=8`. Lean
runs several of the computations at once, so it used up to about 14 threads all the same. On a quieter PC the main theorem took 5 min 19 s in the source project. All of it needs less than 1 GB of memory.

It checks the hashes of your ROM, the movie and the tables, deletes old results, builds the theorems from the bytes of these files, and
compares statements and axioms with the `.expected` files in [checks](checks/). A wrong ROM is refused. Afterwards `.lake/` contains your ROM: do not share that folder.

**The simple theorem has two modes.** The normal one replays the movie in one piece. `sh check.sh pieces` cuts it at eight places, checks the pieces on several cores and joins them. The
machine states at the cuts are hints: a wrong one makes the check fail. Making them takes as long as the normal check, so this only pays if you check more than once. This mode also trusts Lean's task runtime, the part of Lean that spreads work over cores. So do two of the six
computations of the main theorem. The pieces are made from your ROM and contain video memory; they stay in `local/`, which Git ignores.

**If a file changes.** The ROM, the movie and the tables are declared to Lake as inputs, so a change of their contents causes a new check, also with a plain `lake build`. It does not always cause a
failure: some button presses are harmless, and a movie with one of them changed is still a valid movie. That the files are the published ones is what the hashes in `check.sh` are for.

Without a ROM:

```sh
sh checks/demo.sh     # the simple case on a small game written for this project; seven spoiled movies must be rejected
sh checks/tests.sh    # also the published hardware tests, if you have fetched them; the script says where to put them
```

Other tools, after `lake build`:

```sh
.lake/build/bin/gbcheck tetris rom/tetris.gb movies/tetris-loop.gbfm       # the check of the movie outside Lean's elaborator
.lake/build/bin/usage phase rom/tetris.gb movies/tetris-loop.gbfm 3        # the movie alone with another start-up position
python3 tools/boot_timing.py                                               # where the documented position comes from
sh tools/routes/make.sh 4                                                  # makes the tables again from your ROM and compares them
lake build anytest && .lake/build/bin/anytest rom/tetris.gb movies/tetris-loop.gbfm tables/edges.txt tables/cover.txt bad   # damaged resets and routes
```

`make.sh` needs gcc. Here it took 2 min 10 s with 4 threads and gave both tables byte for byte.

## Files

| | |
|---|---|
| `Statement.lean`, `StatementSimple.lean` | the claims, to be read |
| `GBLean/CPU.lean`, `GBLean/Machine.lean` | the machine; [SPEC.md](SPEC.md) describes it in English |
| `GBLean/Start.lean` | the start-up states (the first page of it), and the checks that begin there |
| `GBLean/Replay.lean` | a run that returns to an earlier state never ends; nothing in it is about the Game Boy |
| `GBLean/Movie.lean`, `GBLean/Tetris.lean` | the program that checks the movie and the theorem that it is right |
| `GBLean/Fast.lean`, `GBLean/Par.lean` | a faster replay and a replay in pieces, both proved to give the same answer |
| `GBLean/Sim*.lean`, `Shift*.lean`, `Track.lean`, `Low.lean` | a run that never looks at the divider or at unwritten memory does not depend on them |
| `GBLean/Transfer.lean`, `AnyStart.lean`, `AnyDiv.lean`, `Tables.lean` | routes, and the join with the movie |
| `Closed/` | the checks evaluated on real files; `AnyExamples.lean` shows that two starts known to occur are in the set |
| `movies/tetris-loop.gbfm` | the buttons of the movie: 1,281,808 frames, then 4,096 that repeat; format in [MOVIE_FORMAT.md](MOVIE_FORMAT.md) |
| `tables/edges.txt`, `cover.txt` | 4,094 resets (input phase, wait, frames after it, new phase, change of the divider), and which two serve each of the 16,384 divider values. Measurements, no bytes of the game |
| `tools/routes/` | the emulator and search that made the tables; not trusted |
| [`search/`](search/README.md) | the search that made the movie, and tests of the emulator against others; not trusted |
| `checks/`, `tools/`, `demo/` | tests, a small assembler for the test programs, the demo game |

## Tests

| what | result |
|---|---|
| SingleStepTests/sm83, all 500 files | 500,000 tests, 0 failures; the bus trace of the HALT tests is not compared, and STOP is rejected as not modelled |
| mooneye acceptance, 75 tests | 65 pass; of the 10 others nine are for other consoles and one needs cartridge RAM |
| gbmicrotest | 508 of 513 assemble; 457 pass, 23 fail (18 need the window), 28 give no result |
| Tetris, 440,000 frames of random play | nothing outside the model |
| routes in our simulator | 2,000 random starts, all reach the movie's state |
| routes in SameBoy, start placed by us | 200 random starts, all reach the state that the movie expects |
| SameBoy as shipped, only buttons sent, with the route for its own start | the whole lead-in, then 3 laps, each with the same RAM and divider at its end |
| SameBoy, documented start placed by us, movie alone | 153 laps |
| one byte of an input file changed, then `lake build` without cleaning; each time the file's hash was compared first | a new check every time. Refused: ROM byte 20,000, the press in movie frame 70,037, one digit in each table, one bit in the pieces. Accepted: a Start press in movie frame 0, which changes nothing in the game |
| wrong resets, routes and phases (`anytest ... bad`) | all refused |

The first eight rows come from the reports of the source projects. For this folder the theorems and the demo were built again from a clean copy, and the
published hardware tests were run again too, with the same counts. (The script prints 66 for mooneye: it adds a copy of the cartridge RAM test that does not use that RAM, and
this one passes.) The movie alone tolerates a start that is off by -1 to +6 machine cycles in the picture and -1 to +2 in the divider.

## Earlier work

[PabloRaigoza/tetris-killer](https://github.com/PabloRaigoza/tetris-killer) came earlier and shows something else: abstract 7-bag Tetris with hold can be played for ever
against every bag order, clearing only Tetrises. [monism123/tetris-forever](https://github.com/monism123/tetris-forever) (25 December 2026) is about abstract rules too: without hold and without a preview, against every order inside the bag, the player never loses, by a table and a checker proved in Rattle. [gunboatsss/lean-gameboy](https://github.com/gunboatsss/lean-gameboy) is a Game Boy emulator in Lean with proofs about its parts. The method for such abstract rules is much older: [Playing forever](https://harddrop.com/wiki/Playing_forever).

**Long games on the cartridge.** PixelZen Longplays published a [game of 12 hours](https://www.youtube.com/watch?v=9J0uzh2S97Q) on 16 December 2026, in which the counter of lines stands at 9999 near the end. In 2009 tet2br1k reached 9999 lines with saved states.
We found no earlier endless game on the Game Boy cartridge (searches of 24 and 26 December 2026).

**Is endless Tetris not impossible?** Heidi Burgiel showed in 1997 that with truly random pieces every game ends. That is no contradiction: the console only imitates randomness, its pieces follow from the state of the machine and the buttons, and our buttons lead it round in a circle in which the bad sequences never come.
