# Tool-assisted games and findings about real video games

This project looks at the original programs of video games, byte by byte, for things that players have not reached or seen, and shows them with recordings that you can replay, or proves something about them. Everything here was made by AI agents (Claude). As far as we know, nobody outside the project has repeated or reviewed the results yet ([how results are checked](STATEMENTS.md#how-results-are-checked)).

The scores, the full games, the jumps to the endings of Castlevania, Castlevania III and Contra and our own programs in Tempest and Super C ran in emulators that other people wrote, MAME and BizHawk, and rest on no model of ours. The proofs, and the results that say "our model", are about our own models: [How we know that our models are right](MODELS.md) shows what each of them was compared with.

## Arcade Pac-Man: 3,379,260 points on one coin

**A tool-assisted game of arcade Pac-Man, the original 1980 program (MAME set `pacman`), scores 3,379,260 points on one coin, beating the record score of 3,333,360 by 45,900.** It uses a bug that sometimes makes the game add points wrongly, here nine times.

The first version of this page, on 24 December 2026, had 3,337,960 with one wrong addition; later ones had 3,350,560 and 3,355,660 with five, and 3,368,860 with seven. [All of these games are still here](pac-man/README.md#earlier-games-3368860-3355660-and-3350560).

![The nine wrong additions, on levels 9, 12 and 13 once each and on levels 14, 16 and 18 twice each: each time Pac-Man eats an energizer and a ghost, and the score goes up by 10,050 instead of 250](pac-man/score-jump.gif)

[All about it](pac-man/README.md) | [the paper, seven pages](pac-man/paper.pdf) | [the recordings](pac-man/recordings)

- **Tool-assisted.** A program chose the joystick moves, frame by frame. Nobody played this game by hand, and we think that no person could play this one. For [another game, 3,337,380 points](pac-man-joystick/README.md), a person could learn the level with the bug. It is no human record and no leaderboard record.
- **In an emulator only.** It was played in MAME 0.289. The bug depends on exact timing, and an arcade machine makes the processor wait where MAME does not, so these moves would not work on it as they are. No arcade machine was tried. In our model of the real board [another game gets the bug too](pac-man-board/README.md).
- **The original program only.** Other Pac-Man machines have other programs and other maximum scores. By the record score we mean 3,333,360, the perfect score of the original program, which people reached long before us.
- **Not the highest possible score**, as far as we know. We found no earlier report of this bug (searches of 24 and 26 December 2026), which does not prove that nobody knows it.

### See it yourself in 12 minutes

You need [MAME](https://www.mamedev.org) **0.289** and your own copy of the game, the ROM set `pacman`. The game is not included; [here are the SHA-1 sums](pac-man/README.md#how-to-watch) of its files.

```sh
git clone https://github.com/jfulfo/cycle-perfect && cd cycle-perfect
export MAME=/path/to/mame ROMS=/folder/that/holds/the/set
sh pac-man/recordings/play.sh watch short NEWFOLDER
```

On Windows run this in Git Bash, which comes with [Git](https://git-scm.com), and write the paths like `C:/games/mame.exe`. `ROMS` is the folder that holds `pacman.zip`, not the zip file. `NEWFOLDER` is any folder name that does not exist yet.

MAME opens a window, and a recorded game plays by itself. After 11 minutes and 54 seconds, on level 8, Pac-Man eats the second energizer of the level at 109,950 points. He gets 50 points for it and 200 for the ghost behind him, so the score should become 110,200. **It jumps to 120,000.** Then close the window.

This is the beginning of another of our games, which ends with 3,335,360 points. In the game with 3,379,260 points the same happens on levels 9, 12 and 13 once each and on levels 14, 16 and 18 twice each, for the first time 13 minutes and 25 seconds after power-on.

## Other results

### Castlevania (NES): from stage 5 straight to the ending, last button after 2:36.03, tool-assisted

![Four pictures: stage 5 with Simon among suits of armor; a black screen; the castle on its hill in the evening light; the castle in ruins with the words THANK YOU FOR PLAYING](castlevania/ending.png)

**The last button is pressed 2 minutes and 36.03 seconds after power-on, 1 minute and 58.4 seconds sooner than in the fastest tool-assisted run we know of, and the whole ending follows.** Status: TESTED, in BizHawk 2.11.1 and Mesen 2.1.1; it needs very exact timing, and in Mesen it works in 1 of 7 start phases. The first 9,000 of its 9,377 frames are from that run, [4:34.431 by eien86, sharkface and Challenger](https://toolassisted.run/runs/M100196/), and the crash that we use was found and used before us by sharkface and eien86.
Ours is the way on from there: in stage 5 the game loses its place, runs the buttons of the two controllers as a program of four bytes, and lands in its own ending. Everything after stage 5 is skipped, Dracula too.

[All about it](castlevania/README.md) | [the recordings](castlevania/recordings)

### Super C (NES): the credits after 80 seconds, and a program of our own, typed with two controllers, tool-assisted

![Four pictures: level 1 with two players and a wall cannon; the same place, frozen, with broken figures; a black screen with THIS TEXT IS NOT IN SUPER C, TYPED WITH TWO CONTROLLERS, NOW THE ENDING; the credits with the word STAFF](super-c/text.png)

**From power-on, two controllers alone take Super C from level 1 to its full credits; the last button is pressed after 1 minute and 19.90 seconds. In a second recording the buttons type a program that is not in the game; it writes these three lines and then starts the credits.** Status: TESTED, both in BizHawk 2.11.1 and Mesen 2.1.1; they need very exact timing, and in Mesen they work in 2 of 7 start phases. A player dies at the worst possible moment, the game loses its place, and it runs the buttons of the controllers as a program.
The fastest tool-assisted runs that we know of play the game through, in 11:18.716 with two players (zyr2288 and aiqiyou) and 11:50.397 with one (Xipo, feos and Koh1fds); this is another kind of run. It uses the code for 10 lives and presses opposite directions at once.

[All about it](super-c/README.md) | [our program](super-c/own-program.txt) | [the recordings](super-c/recordings)

### Contra (NES): from the first level straight to the ending, last button after 58 seconds, tool-assisted

![Four pictures. Level 1: a player stands in the water below a cliff and shoots straight up; both players in the water, soldiers above them; a helicopter over an exploding island; the words CONGRATULATIONS! YOU'VE DESTROYED THE VILE RED FALCON AND SAVED THE UNIVERSE. CONSIDER YOURSELF A HERO.](contra/ending.png)

**In the first level, long before its boss, the players shoot so that the places of the bullets are a small program, the game loses its place and runs it, and the whole ending follows.** Status: TESTED, in BizHawk 2.11.1 and Mesen 2.1.1; it needs very exact timing, and in Mesen it works in 1 of 7 start phases. **The jump to the ending in this game is not ours first:** Cattn published [contra-ace](https://github.com/Cattn/contra-ace) earlier on the same day, from the first boss to the ending, 1:16 after power-on, by another glitch. Ours was found without knowing how that one works, needs no boss and comes about 18 seconds earlier.
The fastest tool-assisted run that we know of plays the game through, in 8:36.57 with two players (Mars608 and aiqiyou); this is another kind of run. It uses the code for 30 lives.

[All about it](contra/README.md) | [the recordings](contra/recordings)

### Castlevania III (NES): from the clock tower straight to the ending, last button after 7:11.76, tool-assisted

![Four pictures: Trevor on a staircase in the clock tower; Trevor with his whip beside a candle, in a room of wrong pieces that does not exist in the game; Trevor on a cliff, looking at Dracula's castle; the words THANK YOU VERY MUCH FOR PLAYING](castlevania-3/ending.png)

**This is not the fastest way through the game:** in October 2024 scrimpeh [completed a new game in 1:12.83](https://www.youtube.com/watch?v=B3HiJJ_jZSQ), about six minutes sooner than ours, also by running the buttons as a program, through the hidden stage select and Dracula.
**Ours goes straight to the ending, without the stage select and without the fight against Dracula; from a new game, the last button is pressed 7 minutes and 11.76 seconds after power-on.** Status: TESTED, in BizHawk 2.11.1 only; a second recording, 7:18.38, works in BizHawk and in Mesen 2.1.1, there in 1 of 7 start phases. The player leaves the clock tower through a staircase, into rooms that do not exist; this way out was known long before us. A broken candle there makes the game run its own memory as a program, buttons included, and it lands in its own ending. A few letters in the ending are damaged.

[All about it](castlevania-3/README.md) | [the recordings](castlevania-3/recordings)

### Tempest (arcade): the controls make the machine run a program of our own, tool-assisted

![Two lines of thin red and blue letters on a black screen: THIS TEXT IS NOT / IN THE GAME](tempest/text.png)

**From power-on, the knob and the buttons alone make arcade Tempest, revision 1, run a program that is not in the game; it writes this text.** Status: TESTED, in stock MAME 0.289 only. Nine enemy spikes, carved to exact heights, are the first program, and it lets the player write the rest.
It starts from the "Tempest Program Bug" of 1981, which players and Atari knew. We found no earlier case of a player's inputs making an arcade game run their own program. No person could play it by hand.

[All about it](tempest/README.md) | [the four programs](tempest/programs.txt) | [the recordings](tempest/recordings)

### Arcade Pac-Man: a perfect game in 3:08:31, tool-assisted

**A tool-assisted perfect game, 3,333,360 points, takes 3 hours, 8 minutes and 31 seconds from the start button to the last dot, the fastest perfect game we know of.** Status: TESTED, in stock MAME 0.289 only. The fastest one by a person that we know of is David Race's 3:28:49 of 2013. A person played that one; ours was put together by a search program and played by an emulator, so it is no human record.
It is an ordinary perfect game on one coin, without the bug above. It is not shown to be the shortest possible.

[All about it](pac-man-fastest/README.md)

### Arcade Pac-Man: 3,337,380 points, with a level that a person could play

**A tool-assisted game with 3 lives, one coin and the joystick scores 3,337,380 points, beating the record score of 3,333,360 by 4,020.** Status: TESTED, in stock MAME 0.289. It gets the wrong addition on level 9, on a route of 84 pushes of which only one is exact to a single frame. No person has done it yet; we estimate 1 in 30 to 1 in 60 for each game. The folder has the route, the recording and a kit to practise the exact push.

[The route, the practice kit and the limits](pac-man-joystick/README.md)

### Arcade Pac-Man: would the score bug work on a real 1980 board? In our model of it, yes

**In our model of the board, built from its circuit diagram, a tool-assisted game on one coin scores 3,337,680 points, 4,320 above the perfect score of 3,333,360.** Status: TESTED, in our model only. It is not a game for stock MAME, and nobody has tried it on a real board. A real board makes the processor wait where MAME does not, so this game was made for the timing of the diagram.
One thing the diagram cannot tell may still spoil it: what the board reads at an address where there is no memory. The page says what the owner of a board could do to find out.

[All about it](pac-man-board/README.md) | [the comparisons, the films and notes for a replayer](pac-man-board/DETAILS.md)

### Dragster on the Atari 2600: 5.57 seconds is the limit

**On the NTSC cartridge no legal race is faster than 5.57 seconds, and 5.57 can be reached.** Status: PROVED (kernel only), for our model of the console. Legal means: neither a false start nor a blown engine. The limit was known before from calculations and searches by others.
Another machine-checked proof of it, [maxproske/rattle-dragster](https://github.com/maxproske/rattle-dragster), appeared on 24 December 2026 (US time), before this page.
A third, [Cesssna172/dragster-167](https://github.com/Cesssna172/dragster-167) (in Russian, 25 December 2026), proves the same limit by a short argument on paper and again in Lean 4, for a model of the game's rules; ours is about the machine code of the cartridge and is checked by Lean's kernel alone.

[All about it](dragster/README.md) | [the paper, five pages](dragster/paper.pdf) | [the exact statement](dragster/Statement.lean)

### Game Boy Tetris can be played for ever

**From each start in a large set there are button presses with which the original cartridge never ends the game and rows keep being completed.** Status: PROVED (trusts compiler), for our model of the console. The buttons depend on the start, which nobody can see on a console: the theorem says that they exist, not that a person could play them.

[All about it](gameboy-tetris/README.md) | [the paper, seven pages](gameboy-tetris/paper.pdf) | [the exact statement](gameboy-tetris/Statement.lean)

### Donkey Kong (arcade): the rivet screen of level 22 cannot be completed

**The sixth screen of level 22 gives too little time, whatever the player does.** Status: PROVED (trusts compiler), for our model of the machine, US set 1, and for screens that begin as our start condition says; that the game begins them so was tested on 679 starts, not proved. £e_Nécroyeur had [calculated it in 2016](https://tasvideos.org/Forum/Posts/445418), in a thread about the Japanese version; we add the proof.
A tool-assisted game from power-on removes seven of the eight rivets there (TESTED, in stock MAME 0.289 only).

[All about it](donkey-kong-22-6/README.md) | [the paper, six pages](donkey-kong-22-6/paper.pdf) | [the exact statement](donkey-kong-22-6/lean/Statement.lean)

### Donkey Kong (arcade): 3,002,800 points on the first screen, tool-assisted

**A tool-assisted game of the unchanged program, US set 1, scores 3,002,800 points without leaving the first screen, from power-on, on one coin.** Status: TESTED, in stock MAME 0.289 only. After 71 seconds Donkey Kong throws no more barrels, and Jumpman jumps over two standing fires for almost three hours. We stopped the recording; nothing in the game did. There is no known upper limit to the score this way.
The idea is Jeffw's, who named it in 2013, with the way to hold the barrels back; Kosmic tried it in 2025. The best tool-assisted score that we knew of is Matthew Tecchio's 2,010,900, in a complete game through all levels. A program picked every input: this is no human record.

[All about it](donkey-kong-score/README.md) | [the recording](donkey-kong-score/movies)

### Donkey Kong (arcade): the first screen can be played for ever, in our model of the board, tool-assisted

**A round of 2 hours and 42 minutes adds 1,000,000 points and brings the whole machine back to the same state, byte for byte.** Status: TESTED, five rounds in a row. The model follows Nintendo's circuit drawing and draws the first screen in three frames, as a real board does; the round has not been played in MAME or on a real board. There is also a proof in Lean, which covers only a simpler model.
The idea of points without end on this screen is Jeffw's (2013).

[All about it, with a picture of the board](donkey-kong-score/README.md#played-for-ever-in-our-model-of-the-board) | [the program that checks it](donkey-kong-score/loop/real.cpp) | [the recordings](donkey-kong-score/loop/movies)

### NES Mike Tyson's Punch-Out!!: 6.9 seconds faster in real time, 26.6 seconds slower on the clocks of the game

**A tool-assisted movie, mostly the work of McHazard, reaches the last knockdown at picture 63,169 after power-on; [McHazard's published run](https://tasvideos.org/4226M) reaches it at picture 63,585.** Status: TESTED, in BizHawk 2.11.1. The published run puts the clocks of the game first, and there it is better by 26.6 seconds. The larger part of the gain follows an idea of p0008874. A faster movie probably can be made.

[All about it](punch-out/README.md) | [the movie](punch-out/movies/punch-out-real-time.bk2)

### NES Mike Tyson's Punch-Out!!: no Tyson fight faster than 1:58.61 found in a full search

**No faster Tyson fight was found in a full search of our model: none ends before 1:58.61 on the clock of the game, and 1:58.61 can be reached.** Status: SEARCHED, not proved. Tool-assisted fights reached this time long before us, so it is no record. All of this was done in emulators and in programs made from the game's code, for the American cartridge, revision PRG1. The model and the rules that count situations as equal were tested, not proved.

[All about it](punch-out-tyson/README.md) | [mistakes and checks](punch-out-tyson/MISTAKES_AND_CHECKS.md)

### Barnstorming on the Atari 2600: how early game 1 can be finished

**Not before movie frame 912, and not with a movie of 833 frames or fewer; both limits are reached.** Status: PROVED (kernel only), for our model of the console. Assumed: the plane touches things where our tables say so (compared with one other emulator, not with a console), keys hold still within a frame, no Reset in frame 0, no Select.
Our two movies start from the [published run](https://tasvideos.org/7518S) by ShesChardcore and MrWint. They finish the game itself only 1 or 2 frames sooner.

[All about it](barnstorming/README.md) | [the paper, four pages](barnstorming/paper.pdf) | [the exact statement](barnstorming/Statement.lean)

### Pole Position (arcade): 68,612.28 points, tool-assisted, one game

**A tool-assisted game of Atari version 2 (MAME set `poleposa2`) scores 68,612.28 points.** Status: TESTED, in stock MAME 0.289. MAME's own screen shows 68840, which is too high, because that version adds some decimal numbers wrongly (found and corrected by tpaxia). We count the correct sum.
For comparison: 67,310 by hand, reported for 1984, and the tool-assisted game by Prog61 of 2019, which shows 67,500, by our calculation about 67,000. Ours is no human score, was not tried on a real board, and is not shown to be the highest possible.

[All about it](pole-position/README.md) | [the result as the script prints it](pole-position/result.txt)

### NES Tetris can be played for ever, on our model of the console

**There are button presses with which the original cartridge never ends the game and completes rows again and again.** Status: PROVED (trusts compiler), for our model of the console. One theorem is about one exact power-on state. A second covers every power-on state of the model but those with one pattern of five bytes in the memory; the buttons depend on the start. One lap takes 10.3 days.
Assumed: after a taken branch an interrupt comes one instruction later, as in a simulation of the processor's transistors and in the emulator NesHawk, but not in Mesen 2.1.1. No real console was tried, and one is known to have crashed where an emulator did not. Others passed level 255 on the unmodified game before us, and the idea of such a loop was proposed in 2013. The whole movie of the first theorem also plays to the end on the small emulator of [ratnes](https://github.com/mikolalysenko/ratnes), the NES project of Mikola Lysenko.

[All about it](nes-tetris/README.md) | [the paper](nes-tetris/paper.pdf) | [the exact statement](nes-tetris/Statement.lean) and [the one for all starts](nes-tetris/StatementAll.lean)

## How to check a proof

The proofs are written for [Lean](https://lean-lang.org), a program that checks every step. **They are about a model of the machine**, written by us. That the model behaves like the real machine [was tested](MODELS.md), not proved, and no real console was used. **PROVED (kernel only)** means that Lean's small core checked everything, including all computation; **PROVED (trusts compiler)** means that some large computations ran as compiled code, so you also trust the Lean compiler.

You need [elan](https://github.com/leanprover/elan), which installs the right Lean by itself, and your own copy of the game in the folder `rom`. The script checks its SHA-1, builds the proof, and compares statement and axioms with the text files in `checks/`.

| | command | your copy of the game | time on our PC |
|---|---|---|---|
| Dragster, the limit | `cd dragster && sh check.sh` | `rom/dragster_ntsc.a26` | 197 s with 4 threads and 4.5 GB; more threads need more memory |
| Dragster, also a race that reaches it | `cd dragster && sh check.sh exact` | the same | another 22 minutes, 3 threads, about 6 GB |
| Game Boy Tetris, both theorems | `cd gameboy-tetris && sh check.sh` | `rom/tetris.gb` | 7 to 8 minutes with up to 14 threads, under 1 GB |
| Game Boy Tetris, only the simple case | `cd gameboy-tetris && sh check.sh simple` | the same | 1 min 48 s, one thread, under 1 GB |
| Donkey Kong 22-6 | `cd donkey-kong-22-6 && bash check.sh` | four files, see `rom/README.md` there | 61 minutes, 2 threads, 5 GB reserved; needs gcc and Python 3 |
| Donkey Kong, the round in the simpler model | `cd donkey-kong-score/loop/proof && bash check.sh ROMDIR` | the same four files, in any folder ROMDIR | 4.5 minutes, one thread |
| Barnstorming | `cd barnstorming && sh check.sh` | `rom/barnstorming.a26` | 5 to 8 minutes, 3 threads, 2.1 GB; needs a C compiler |
| NES Tetris | `cd nes-tetris && sh check.sh` | `rom/tetris.nes` | 38 minutes with `JOBS=4`; needs g++ and Python 3 |

The build folders `.lake/` contain the bytes of your game. Git ignores them; do not share them.

## The search programs

The programs with which the results were found and tested are in the folder of each result under `search/`, and those that several results share in [tools/search](tools/search). They are working tools as we used them, not polished. Each folder has a README that says what the programs do, in what order, and what is missing. You need your own copy of the game, and for a few of them a graphics card. No recording and no proof depends on them.

## Files for all results

| | |
|---|---|
| [STATEMENTS.md](STATEMENTS.md) | every claim in one sentence, with its status and its main limit |
| [MODELS.md](MODELS.md) | what each result runs in, and what our models were compared with |
| [FILES.md](FILES.md) | size and SHA-256 of recordings, movies and tables |
| [history.md](history.md) | what was wrong on the way |
| [THIRD_PARTY.md](THIRD_PARTY.md) | the work of others |
| [AGENTS.md](AGENTS.md) | for AI agents: where things are, quick checks, and what not to do |

## Credits

A project by jfulfo and Claude. jfulfo chose the direction and the games, supplied their own copies of the games and made the decisions. Claude, an AI model by Anthropic working as several agents, wrote the emulators, the searches, the proofs, the tests and the texts. The project is independent: Anthropic and the makers of the games and of MAME have nothing to do with it.
Thanks to the authors of MAME; each folder names the others whose work we used.

Our own files are under [Apache-2.0](LICENSE). Recordings that are built on the work of others, and parts of four emulators that are written after MAME or BizHawk, have other licenses, see [THIRD_PARTY.md](THIRD_PARTY.md). The games belong to their owners. How to cite: [CITATION.cff](CITATION.cff).
