# Notes for AI agents

This repository holds results about old video games: recordings of button presses that anyone can replay, and proofs that a computer can check. Read this file before you explain, replay, check or change something here. [README.md](README.md) is the text for people.

## Where to look

| question | file |
|---|---|
| What exactly is claimed, and how sure is it? | [STATEMENTS.md](STATEMENTS.md): every claim in one sentence, with its status and its main limit |
| How was one result made and tested? | the `README.md` in its folder; some folders also have a `paper.pdf` |
| What is the exact statement of a proof? | `Statement.lean` in its folder. If a text differs from it, that file counts |
| With which programs was it searched? | `search/README.md` in its folder; shared programs are in [tools/search](tools/search) |
| Are the models right? | [MODELS.md](MODELS.md) |
| Size and SHA-256 of a recording or table? | [FILES.md](FILES.md) |
| What went wrong on the way? | [history.md](history.md) |
| Whose work was used? | [THIRD_PARTY.md](THIRD_PARTY.md), and "What is not ours" in the folders |

## When you describe a result

- **Give the status word as it stands:** TESTED, SEARCHED, PROVED (kernel only) or PROVED (trusts compiler). They mean different things; [STATEMENTS.md](STATEMENTS.md) explains them. Do not call a TESTED or SEARCHED result proved.
- **Say "tool-assisted".** A program chose the inputs. No score or time here is a human record.
- **Say where it runs.** Most games were played in MAME or BizHawk. The proofs, Donkey Kong "for ever" and the Pac-Man game for a real board (`pac-man-board`) are about our models. Nothing here was run on a console or an arcade machine.
- **Say how it was checked.** [STATEMENTS.md](STATEMENTS.md#how-results-are-checked) has the exact words, for the replays by a second agent and for checks from outside the project. Do not make more or less of it.
- **Name the people whose ideas and work it stands on.** Each folder lists them.
- Take numbers from the files, not from memory. If you ran something yourself, say what you ran and what it printed.

## The games are not included

You need the user's own copy of the game. If it is missing, name the file that is needed and stop there. Do not download it, and do not look for another place to get it. The scripts for the proofs check its SHA-1.

## Quick checks

Good first steps, each a few minutes at most. `NEWFOLDER` is a folder that does not exist yet. On Windows use Git Bash and paths like `C:/...`.

| check | command | what it should show |
|---|---|---|
| Pole Position, the whole race, about 20 seconds; MAME 0.289, set `poleposa2` | `cd pole-position && bash run.sh /path/to/mame /folder/with/roms -video none -sound none -nothrottle` | the text in `result.txt`: 68,612.28 points |
| Pac-Man, the perfect game, about 2 minutes; MAME 0.289, set `pacman` | `cd pac-man-fastest && MAME=/path/to/mame ROMS=/folder/with/roms sh play.sh report NEWFOLDER` | last dot in frame 686363, score 3333360, time 3:08:31.4 |
| Pac-Man, a wrong addition of 10,000 points too many, 10 seconds, same set | `cd pac-man && MAME=/path/to/mame ROMS=/folder/with/roms sh recordings/play.sh report short NEWFOLDER` | a line "not explained by the rules", near frame 43262: 109,950 becomes 120,000 |
| Pac-Man, the level that a person could play, with its control, about 12 seconds, same set | `cd pac-man-joystick && MAME=/path/to/mame ROMS=/folder/with/roms sh play.sh short NEWFOLDER` | `OK` twice: 140010 with the wrong addition, 130210 in the control |
| Pac-Man in our model of the real board, about 10 seconds; needs a C compiler and the files of the set `pacman`, no MAME | `cd pac-man-board && sh check.sh /folder/with/roms` | `OK` three times: 129,990 becomes 140,040 in A and B, and no wrong addition in the control |
| Tempest, the program started with the controls, about a minute; MAME 0.289, set `tempest1` | `cd tempest && MAME=/path/to/mame ROMS=/folder/with/roms sh play.sh check NEWFOLDER` | `OK` after the line "own program: running"; the text is in `NEWFOLDER/tempest-1/end.png` |
| Castlevania, from stage 5 to the ending, about a minute and a half; BizHawk 2.11.1 and your own copy of the American version, first revision, on Windows in Git Bash | `cd castlevania && BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/castlevania.nes sh play.sh check NEWFOLDER` | the ending begins in frame 9381, and `OK` at the end. With `control` after `NEWFOLDER` no ending comes, and it must say `FAILED` |
| Castlevania III, from the clock tower to the ending, about four minutes; BizHawk 2.11.1 and your own copy of the American version, on Windows in Git Bash | `cd castlevania-3 && BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/castlevania3.nes sh play.sh check NEWFOLDER` | the ending begins in frame 25948, and `OK` at the end. With `control` after `NEWFOLDER` no ending comes, and it must say `FAILED` |
| Super C, our own program and the credits, about a minute; BizHawk 2.11.1 and your own copy of the American version, on Windows in Git Bash | `cd super-c && BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/super-c.nes sh play.sh check NEWFOLDER text` | the three lines on the screen, and `OK` at the end. With `text-control` in place of `text` the first line ends with SUPER E, and it must say `FAILED` |
| Contra, from the first level to the ending, about a minute; BizHawk 2.11.1 and your own copy of the American version, on Windows in Git Bash | `cd contra && BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/contra.nes sh play.sh check NEWFOLDER` | the ending begins in frame 3487, and `OK` at the end. With `control-shot` after `NEWFOLDER` no ending comes, and it must say `FAILED` |
| Game Boy Tetris, the simple case, 2 to 4 minutes; needs [elan](https://github.com/leanprover/elan) | `cd gameboy-tetris && sh check.sh simple` | the last line `OK: ReportSimple is as published` |

The programs in the `search` folders are working tools, and no check needs them. Some take hours, several gigabytes of memory or a graphics card: ask before you start one.

The other proofs take from 3 minutes to over an hour. The table under "How to check a proof" in [README.md](README.md) gives the command, time and memory of each. Look at the memory before you start one, and do not start several at once.

## If a check fails

1. **Is it the same version?** The recordings are for MAME **0.289** and BizHawk **2.11.1**, unchanged. In another version the timing can differ, and the game then goes another way after a while.
2. **Is it the same game?** Compare the ROM set or SHA-1 with the README of the folder. Other versions of a game do not work.
3. **Were the line ends changed?** `.gitattributes` turns that off. Files copied in another way may have been changed; compare them with [FILES.md](FILES.md).
4. If it still fails, report the command, the versions and the output as they are. A failed check is worth knowing. Do not change the recording, the statement or the expected output to make it pass.

## If you change something

- **Never commit a game or parts of it:** no ROM, no memory dump, no save state, no `.lake/` folder (the build puts the bytes of the game there), and nothing that a program in a `search` folder makes from the game.
- Do not edit recordings, movies, tables or files named `*.expected`. If one really has to change, check it again from the start and update [FILES.md](FILES.md).
- Keep each claim the same in the folder's `README.md`, in [README.md](README.md) and in [STATEMENTS.md](STATEMENTS.md).
- A new claim needs a command that checks it, a control that must fail, and its limits.
- Use plain words, and put what was achieved first.
