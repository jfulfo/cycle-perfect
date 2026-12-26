# Donkey Kong 22-6 (arcade, US set 1): the rivet screen of level 22 cannot be completed

**The last kill screen of Donkey Kong cannot be beaten.** In 2025 it was shown that the famous end of the game, 22-1, can be passed. Five screens later, on 22-6, the rivet screen gives too little time. This folder has two results about it, of two different kinds. The [paper](paper.pdf) explains both.

| | status |
|---|---|
| **The screen is never completed**, whatever the player does, from every start described [below](#the-theorem) | **PROVED (trusts compiler)**, on our model of the board. £e_Nécroyeur had [calculated it in 2016](https://tasvideos.org/Forum/Posts/445418) for the rivet screen of level 22, in a thread about the Japanese version; we add a proof |
| **Seven of the eight rivets can be removed**, in a run that starts at power-on: [a recording](recording/) for MAME 0.289 | **TESTED**: the recording plays back in stock MAME 0.289. Seven is the best that we found |

**Next to the first claim:**

- It is about a **model** of the processor and the board. No real board was tried.
- It starts from a **start condition**: the screen has just begun, with Jumpman, the rivets, the hammers and the timer as the game sets them. That *every* start the game can make satisfies it is **tested** (679 of 679 recorded starts), **not proved**.
- It ends when Jumpman dies. The next attempt is a new start.
- The Lean compiler is trusted for 35 checks of tables. Lean's kernel checked everything else.

**Next to the second:** the recording works in stock MAME 0.289 only. It does not work in BizHawk 2.11.1. It is a tool-made run: a search program found the inputs, and nobody played it.

## The theorem

**Statement** ([lean/Statement.lean](lean/Statement.lean), one page). ROM set `dkong` (US set 1), level 22, screen 6. From every start that satisfies the condition, whatever is done with the stick, the jump button, the coin and start buttons
and the switches, whenever the interrupts come, and whatever the barrels, fires and random numbers do within their tables: as long as the game is in play mode, the program never reaches address 1E85, where a rivet screen is declared
completed, and play mode is only ever left because Jumpman has died, never because the level is completed.

A second agent built it from a fresh copy of the sources: the same statement, no `sorry`, and only Lean's three standard axioms and one for each of the 35 checks.

**Why it is true.** The timer of level 22 gives 4 steps of 212 frames, and after some frames of grace a Jumpman who stands on something dies. From frame 1106 on that is certain; by our calculation the last frame on which a jump could still help is 1221; the proof uses a slightly wider limit, 1,231. All eight
rivets need at least **1,290 frames**. All of these are frames in which the game moves Jumpman; pauses after a hammer hit do not count. The proof goes through 76,151 situations of Jumpman and 714,232 frames, and runs the program's own code in each of them.

### The starts

- The main loop is at its top with an empty stack and any registers. The ROM is byte for byte the one with the four SHA-1 in [checks/rom.sha1](checks/rom.sha1).
- Jumpman stands at his place at the bottom left; all eight rivets are there; both hammers hang in their places. These 59 cells have exactly one value each.
- The timer is as the game sets it on level 22. No hammer hit is being shown.
- Every other cell has a table of allowed values, before or after the bonus life. Level, screen, floors, ladders and the hazard squares have fixed values. Enemies, random numbers, counters, score, lives, number of players and switches have ranges.

### What is assumed

| part | in the theorem |
|---|---|
| player | every read of stick, buttons, coins and switches gives a new arbitrary answer, also combinations that a real stick cannot make. Two lines are assumed to be off: the service switch, which jumps to a ROM that the board does not have, and an unconnected line that restarts the game |
| interrupt | may come between any two instructions, so frames may be short or long. Assumed: not during the first or last few instructions of the handler of the one before |
| random numbers and frame counters | any value at any time |
| timer, enemies, hammers, pauses | inside: proved from the code. Also that no hammer reaches the hazard squares beside Kong |
| **the start condition** | an assumption about the game, tested below |
| **the Z80 and the board** (`lean/DK/Cpu.lean`, `lean/DK/Machine.lean`) | an assumption, tested with SingleStepTests. Sprite memory, memory transfer and sound answer reads with arbitrary values |
| not covered | other ROM sets, changed ROMs, hardware faults, later levels |

### Check it

You need [elan](https://github.com/leanprover/elan), `gcc`, Python 3 and the four files of your own ROM set in `rom/` ([names](rom/README.md)).

```sh
bash check.sh
```

The script checks the SHA-1 of the files and deletes old results. It makes the hints from your ROM: ranges for the memory cells, certificates for the parts of the program, and the table of what Jumpman can do. Lean checks all of them, and a wrong hint makes the
check fail. The table comes from your ROM, so it is not in this folder; [checks/table.sha256](checks/table.sha256) has the SHA-256 of ours. Then the script builds the theorem and compares statement and axioms with [checks/Report.expected](checks/Report.expected).

**We ran it once from a fresh copy of this repository, to its end** (25 December 2026): statement and axioms as published, the table equal to ours. It took 61 minutes with 2 threads, waiting for other work on a busy PC included, and 56 minutes of processor time, with 5 GB reserved. Before that a second agent had built the theorem from the source project.

Afterwards `lean/.lake`, `lean/DK/Seg`, `lean/DK/Tab` and `private/` contain bytes of your ROM or tables made from it: do not share these folders.

### Tests

| check | result |
|---|---|
| start condition on recorded starts, with Lean's own test of the text of the condition | 24 of 24 from MAME 0.289 (8 of them from runs with inputs only from power-on, 16 from set-up runs) and 655 of 655 from our emulator satisfy it |
| wrong starts: Jumpman one pixel off, a rivet missing, more time, a hammer in hand, another level, a changed ROM byte, ... | 112 of 112 refused |
| false tables: a row left out, a distance one larger, a flight one frame shorter | 8 of 8 refused. As a lower bound 1,290 is accepted and 1,291 is refused |
| a changed ROM byte in the test of the rivet count: 1E84 = C8 (the return turned round), 1E82 = 63 (another cell than the count) | refused. More bytes: [checks/controls-rom-bytes.txt](checks/controls-rom-bytes.txt); some changes are rightly accepted, because the screen cannot be completed with them either |
| the parts and tables of the proof against real play | 3,000 random plays and 7 movies, 0 failures |
| processor of the model against SingleStepTests | 1,046,000 tests of the 1,046 instructions in the model, 0 mismatches. The proof shows that the other 558 are never run |

The proof depends on 4,777 of the 16,384 bytes ([checks/rom_coverage.txt](checks/rom_coverage.txt)). The recorded starts are pictures of the game's memory and are not in this folder; `tests/mame_starts.lua` makes new ones. After `check.sh` the controls can be repeated in `lean/`,
with `export DKROM=$PWD/../rom`: `lake build ctl startcond cover`, then `.lake/build/bin/ctl` (false tables: `ctl mut 0` to `ctl mut 8`), `.lake/build/bin/ctl byte ADDRESS VALUE` and `.lake/build/bin/startcond ../rom FILE...`.

### The search before the proof

An exhaustive search had given the same answer earlier: 57,065,041 states without enemies, with the exact timer, repeated by a second program with the same count, and at most seven rivets. A second search without the two squares beside Kong went through 71,547,521
states, again at most seven. The programs of these searches are in [search](search/README.md); the theorem does not use them. An earlier Lean theorem rested on an assumption that was false for the real game and was withdrawn, see [history.md](../history.md).

## The recording

`recording/power-on_22-6_seven.inp` holds inputs only: coin, start, stick, jump. Nothing is written to the game's memory. From power-on it clears all
121 screens of levels 1 to 21 and 22-1 to 22-5 without losing a life, and on 22-6 it removes seven rivets before Jumpman dies.

| | |
|---|---|
| length | 240,196 frames, 66 minutes |
| start of 22-6 | frame 238,172, with 4 lives and 770,400 points |
| rivets removed at | frames 224, 379, 515, 665, 850, 1005 and 1124 of the screen |
| death | frame 1141 of the screen: a fire hits Jumpman in the jump that took the seventh rivet. The time was already out, so landing would have killed him too |

It says nothing about what a person can do.

### How to watch

You need **MAME 0.289** and your own ROM set `dkong` (US set 1). The game is not included.

```sh
MAME=/path/to/mame ROMS=/folder/with/dkong.zip sh recording/play.sh watch NEWFOLDER    # a window at normal speed, 66 minutes
MAME=/path/to/mame ROMS=/folder/with/dkong.zip sh recording/play.sh fast NEWFOLDER     # no window; a picture of the end in snap/
MAME=/path/to/mame ROMS=/folder/with/dkong.zip sh recording/play.sh report NEWFOLDER   # a list of what happens, by a script that only reads memory
```

Add the word `second` at the end for the second recording. The script uses a new empty folder for MAME's settings, because the run needs the default switches (3 lives, bonus life at 7,000, 1 coin 1 credit, upright cabinet).
On Windows run it in Git Bash and give both paths in the form `C:/...`. The same by hand, with the `.inp` in a folder `inp`:

```
mame dkong -noreadconfig -rompath ROMS -input_directory inp -cfg_directory cfg -nvram_directory nvram -skip_gameinfo -playback power-on_22-6_seven.inp
```

### What was checked

| check | result |
|---|---|
| playback in stock MAME 0.289 without any script, each time from empty folders, twice by a second agent | the same end |
| playback with a script that only reads memory, three times by the author's agent | the same events on the same frames, and the same hash of the work RAM over frames 1 to 239,900 (`4ce3c6683b3a7d72`) |
| the copy in this folder, played with `play.sh report` | the same hash; 121 screens completed, no death before 22-6 |
| RAM of our own emulator against MAME, whole run | 239,843 snapshots, 0 differences |
| one input changed (frame 2000) | Jumpman dies on the first screen |
| sound generated, full speed | the same hash |
| **BizHawk 2.11.1**, same inputs | **does not work**: other random numbers from the first screen on, and Jumpman dies there |
| playback in a window at normal speed with sound, with the reading script, as one would watch it | in step to the end; the same hash |

### A second recording

`recording/power-on_22-6_seven_second.inp` is another run from power-on. It was searched from the start with another coin time and other random choices, so the two runs share no game.
It clears the same 121 screens without losing a life, takes the seventh rivet at frame 1124 of the screen too, and **ends by the timer**: Jumpman dies at frame 1148, on landing. (The first run
ends by a fire.) Its rivets fall at frames 223, 379, 515, 665, 850, 1005 and 1124.
The author's agent compared all RAM with MAME over 239,284 frames, 0 differences, and played it back once with the reading script and once without. A second agent did both playbacks again, with its own
script and in empty folders: the same rivets and the same end. So did the copy in this folder, played with `play.sh report ... second`.

### Is seven rivets one lucky start?

- *From real arrivals.* Three searches gave 119 arrivals at 22-6 from the first run, and the wide search below found seven rivets from 102 of them; from the second run, 45 of 53. Many of
  these arrivals are only frames apart. **They are no sample of real games, and no rate can be computed from them.**
- *From a set-up directly at 22-6* (four bytes written once, 400 coin times), two different searches: the narrow one found seven rivets from 28 of 400 starts, the wide one from 350 of 400. These are
  results of two programs, not two estimates of one rate. A miss only means that the search found nothing.

### Limits

- **The recording is for MAME 0.289 and this ROM set.** Barrels and fires follow a random number that depends on single processor cycles. Another version of MAME, another
  emulator or a real board may give other enemies, and then a fixed list of inputs fails. Nothing was tried on a real board.
- Seven rivets do not complete the screen.
- "New" below means that our searches on 24 and 26 December 2026 found nothing earlier.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## Earlier work

- **£e_Nécroyeur** calculated in a [TASVideos post of 20 December 2016](https://tasvideos.org/Forum/Posts/445418) that the rivet screen of level 22 cannot be completed: 1,294 frames are needed and
  the timer gives 1,107. The post stands in a thread about a run on the Japanese version and does not say for which version the numbers are. Ours is about US set 1. So we are not the first to say it. In our count the timer kills from frame 1,106 on; that the one frame is only a different start of
  counting is our guess. The post is a calculation; it has no search and gives no number of rivets.
- zaphod77 wrote on [TASVideos in 2014](https://tasvideos.org/Forum/Topics/2465), without numbers, that the rivets are the true kill screen on versions with the skip glitch.
- **Jeffw** wrote on the [Donkey Kong Forum](https://donkeykongforum.net/index.php?topic=688.msg12511#msg12511) on 9 December 2013 that the famous kill screen, 22-1, can be completed with perfect control of the random numbers, by holding the barrels back; up2ng agreed the next day after a look at the code. Neither showed a game or spoke of 22-6.
- **Kosmic** was there before us, and passed 22-1 to 22-5 and reached 22-6 with tools in 2025. Kosmic's [video of 31 January 2025](https://www.youtube.com/watch?v=CoTQ53iM8c0) says that at best six of the eight rivets can be removed there. Press reports speak of save states in an emulator and [call the screen the true kill screen](https://www.gamesradar.com/games/donkey-kong/after-44-years-donkey-kong-player-discovers-that-the-legendary-kill-screen-isnt-really-the-end).
- Don Hodges' articles explain the kill screen, and the disassembly furrykef/dkdasm helped us to read the program.
- **Matthew Tecchio** published a [tool-assisted full game](https://www.youtube.com/watch?v=Uuv2kWmQ4CI) with 2,010,900 points on 27 October 2026 ([code](https://github.com/matttecchio/DK-x86-AI)). It too starts at power-on and reaches level 22. At the end of the video it is on 22-1, the first screen of that level.
  It scores far more than our recordings, which were not made for points. We did not replay it and used none of its code.
- We are not the first to reach 22-6. As far as we found (searches of 24 and 26 December 2026), new are the proof, the seventh rivet (one more than the best we found), and a run that gets to 22-6 from power-on with inputs only.
