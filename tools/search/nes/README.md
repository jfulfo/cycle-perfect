These are the research programs as they were used, not a finished product; the recording or proof does not depend on them.

# NES emulator for the searches

Used by `castlevania/search`, `castlevania-3/search`, `super-c/search` and `contra/search`. No game is included.

| file | what it is |
|---|---|
| `cpu.hpp` | the processor (6502 without decimal mode), one bus access per cycle. A later version than the ones in `nes-tetris/emulator` and `punch-out-tyson`, with the unstable instructions |
| `nes.hpp` | the small emulator: mappers 0, 1, 2, 4, 5 and 9, with alarms for a program that runs in the memory, jams, or lands inside an instruction |
| `nesfast.hpp` | the same machine, faster: whole blocks of instructions between events |
| `test_any.cpp` | plays random buttons and wild jumps in both and compares the whole state after every frame |
| `prof_sc.cpp` | counts which instructions of Super C run in play |
| `xlat.py` | translates the most used blocks of the user's own ROM to C++, for `nesfast.hpp` |
| `replay.cpp` | plays a button file from power-on and says when the ending comes. Written for this collection |
| `padconv.py` | buttons of a BizHawk movie to the files of the searches. Written for this collection |

## Use

You need Linux or WSL, g++ and Python 3. The programs are compiled for the processor they are built on (`-march=native`). In this folder:

```
g++ -O2 -march=native -w -fpermissive -o test_any test_any.cpp
./test_any game.nes 8 5 0 1000000        # seconds, seed, 0 = both side by side, frames

g++ -O2 -march=native -w -fpermissive -o prof_sc prof_sc.cpp
./prof_sc superc.nes prof.txt 20000
python3 xlat.py prof.txt sc.inc 1C
```

The translated file is optional. A search uses it when it is compiled with `-DNF_XLAT='"/full/path/sc.inc"'`. It is made from the ROM, so do not share it.

## What was tested

**Four recordings, one of each game, were played once, from power-on, with nothing set by hand.** `padconv.py` makes the button file; `replay` plays it and says when bytes of the working memory have the given values:

```
g++ -O2 -march=native -w -fpermissive -o replay replay.cpp
python3 padconv.py ../../../contra/recordings/ending.bk2 c.ev
./replay contra.nes c.ev 3400 9000 18=06 18=06,19=05
```

| recording | here | in BizHawk, from the page |
|---|---|---|
| Contra | the ending begins in frame 3,487, its last page in frame 8,681 | the same two frames |
| Castlevania III, the fast one | the ending begins in frame 25,948, its last page in frame 34,905 | the last page in frame 34,905 |
| Super C, the credits | the call that starts the credits comes in frame 4,799. The run was stopped there, so the credits themselves were not seen here | the call in frame 4,799 |
| Castlevania | **does not reach the ending** | the ending |

**Castlevania from power-on goes out of step** within the first 12 frames, already in the version that its search used. That search never began there: it began with a state from BizHawk at frame 9,000. Why the start differs is not known.

- Everything compiles.
- `xlat.py` made the translated file of the search again, byte for byte, from the old counts. `prof_sc` made those counts again with the emulator version of that time; with this version it was not tried.
- With an earlier version of `nes.hpp`, `test_any` found the fast runner equal to the plain one, 34,000 to 36,000 frames in each of the four games. With this version it was only compiled.

## Where it comes from

The emulator is ours. **Some parts were written after the source of [BizHawk](https://github.com/TASEmulators/BizHawk/tree/2.11.1) 2.11.1**: the sample channel, the exact moment of an interruption, sprite overflow, what the picture chip answers while it draws, and details of mapper 5. They are marked `[BizHawk]` in `nes.hpp`, and the file names stand at its top. They are under the MIT License of the BizHawk team, see [LICENSE-BIZHAWK.txt](LICENSE-BIZHAWK.txt).

`nes.hpp` puts together what the four searches had in four slightly different copies.

## What is missing

**The rules of Mesen for the sample channel** (when a sample is fetched, and for how many cycles the processor then waits). They were written after the source of Mesen 2, which is under the GPL 3. With them we tested whether a recording also works in Mesen. The switch `MES` is still named in the programs but does nothing.
