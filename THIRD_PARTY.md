# The work of others

The [LICENSE](LICENSE) covers our own files. Content that comes from others is named below for each result; we know of no other.

## Pac-Man

**Read, not copied.** Our emulator follows the hardware description in MAME's sources. The annotated disassemblies in [BleuLlama/GameDocs](https://github.com/BleuLlama/GameDocs) and on [cubeman.org](https://cubeman.org) helped us to read the program.
The emulator is in `tools/search/pacman-emulator`, the searches are in the `search` folders; the recordings do not need them.

**The game.** No ROM, disassembly or memory dump is included; one short clip ([pac-man/score-jump.gif](pac-man/score-jump.gif)) shows the screen of the game. The license does not cover the game's graphics in it. The recordings are lists of coin, button and joystick inputs, and contain no bytes of the game.
Pac-Man is a trademark of its owner. The name is used only to say what the results are about.

## Pac-Man, a fast perfect game

**Read and compared, not copied.** We played stored inputs of [PacmanPatternFinder](https://github.com/RelentlessOldMan/PacmanPatternFinder) in our emulator, to see that both count frames alike. None of its routes or code is used or included. The page names the other earlier work.

**The game.** No ROM, disassembly, memory dump or picture is included. The recording is a list of coin, button and joystick inputs.

## Pac-Man, a level that a person could play

**The game.** No ROM, disassembly, memory dump, saved state or picture of the game is included. The recordings are lists of coin, button and joystick inputs. The walls in the two drawings are our own plain lines. The practice kit saves MAME's states on the PC of the reader only.

## Pac-Man, in our model of the real board

**Read, not copied.** The model in `pac-man-board` is our own program. It says what Midway's circuit diagram says, "Pacman B Version Logic Board Circuitry" and M051-00932-B030, which we read at the Internet Archive ([one](https://archive.org/details/pac-man_parts_and_operating_manual_dec_1980_ptm), [two](https://archive.org/details/arcademanual_ms_pacman_p4)). No part of the drawings is here. The memory map follows the hardware description in MAME's sources, and the lengths of the instructions Zilog's manual of the Z80.

**Compared, not included.** [perfectz80](https://github.com/floooh/v6502r), a simulation of the Z80's transistors, in the copy of floooh/v6502r; [zexdoc and zexall](https://github.com/agn453/ZEXALL), tests of the Z80; and the [Pac-Man core of MiSTer](https://github.com/MiSTer-devel/Arcade-Pacman_MiSTer). None of their code is here. The films are linked with the names of their makers in [DETAILS.md](pac-man-board/DETAILS.md#what-films-of-machines-show); no picture of them is here. None of these people has anything to do with this project.

**The game.** No ROM, disassembly, memory dump or picture is included. The recordings are lists of coin, button and joystick inputs. The model names a few addresses in the memory of the game, among them those of the score and the level.

## The NES emulator of the searches

The searches for Castlevania, Castlevania III, Super C and Contra use it.

**Written after the source of others.** Parts of the NES emulator in [tools/search/nes](tools/search/nes) follow the public source of [BizHawk](https://github.com/TASEmulators/BizHawk) 2.11.1. They are marked there and are under the MIT License of the BizHawk team, [included beside them](tools/search/nes/LICENSE-BIZHAWK.txt). For tests we also used rules written after the source of [Mesen](https://github.com/SourMesen/Mesen2); that part is not in this repository, because Mesen is under the GPL 3.

## Castlevania

**The two Castlevania recordings**, [castlevania/recordings/ending.bk2](castlevania/recordings/ending.bk2) and its control, are changed versions of ["warps" in 4:34.431](https://toolassisted.run/runs/M100196/) by eien86, sharkface and Challenger (file `castlevania-warps-16493.bk2`). The [archive of toolassisted.run](https://github.com/ToolAssisted-run/archive/blob/main/LICENSE.md) has it under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode) (read on 26 December 2026). Our recordings are under the same license, not under Apache-2.0.
**What we changed:** frames 1 to 9,000 are theirs, button for button. Frames 9,001 to 9,377 have our buttons, on two controllers; the rest of their run is left out, and empty frames follow. The author line in the files says so. By its authors' notes, stages 1 to 4 of their run are unchanged from [the run by Challenger and eien86](https://tasvideos.org/4840M), published under [CC BY 2.0](https://creativecommons.org/licenses/by/2.0/). None of the authors has endorsed the change.

**Known before us.** The crash stands in the [NESdev wiki](https://www.nesdev.org/wiki/Game_bugs) too; its use, with the list of figures as code, is by sharkface and eien86.

**Used for a test.** We changed a copy of `tools/clocked` of [ratnes](https://github.com/mikolalysenko/ratnes) by Mikola Lysenko for one of the checks; it is not in this repository.

**The emulator** of the searches: [see above](#the-nes-emulator-of-the-searches).

**The game.** No ROM, disassembly or memory dump is included; you need your own copy. The recordings are lists of buttons. The page names a few addresses and instructions. The picture [castlevania/ending.png](castlevania/ending.png) was made with the running game; no license here covers the game's graphics in it. Castlevania is a trademark of its owner. The name is used only to say what the result is about.

## Castlevania III

**Known before us.** Running the buttons of both controllers as a program in this game: scrimpeh, [post](https://tasvideos.org/Forum/Posts/532426) and [recording](https://www.youtube.com/watch?v=B3HiJJ_jZSQ) of 20 October 2024. And the way out of the stairs into rooms that do not exist. We do not know who found that; [the page](castlevania-3/README.md#what-was-known-before) names the earliest descriptions that we found, by David Wonn and Flying Omelette, ThomasMLittle, and KarmaJolt. For the comparison we counted the frames of the movie by zggzdydp and scrimpeh and read the authors' notes on it. We found scrimpeh's post after our recordings were finished. No buttons, files or texts of any of them are in this repository.

**The emulator** of the searches: [see above](#the-nes-emulator-of-the-searches).

**The game.** No ROM, disassembly or memory dump is included; you need your own copy. The recordings are lists of buttons, all our own. The page names a few addresses and instructions. The picture [castlevania-3/ending.png](castlevania-3/ending.png) was made with the running game; no license here covers the game's graphics in it. Castlevania is a trademark of its owner. The name is used only to say what the result is about.

## Super C

**Read, not copied.** The [commented disassembly by vermiceli](https://github.com/vermiceli/nes-super-c) helped us to understand the game and to find the bug. The buttons are our own; no run by others is in the recordings.

**The emulator** of the searches: [see above](#the-nes-emulator-of-the-searches).

**The game.** No ROM, disassembly or memory dump is included; you need your own copy. The recordings are lists of buttons. The page names a few addresses and instructions. Two pictures, [super-c/text.png](super-c/text.png) and [super-c/credits.png](super-c/credits.png), were made with the running game; the license does not cover the game's graphics in them. Super C is a trademark of its owner. The name is used only to say what the result is about.

## Contra

**Read, not copied.** The [commented disassembly by vermiceli](https://github.com/vermiceli/nes-contra-us) helped us to read the game. The description of [contra-ace](https://github.com/Cattn/contra-ace) by Cattn, which jumps to the ending by another glitch, was read for the comparison, not by the agent that searched; nothing of it is used here. The buttons are our own; no run by others is in the recordings.

**The emulator** of the searches: [see above](#the-nes-emulator-of-the-searches).

**The game.** No ROM, disassembly or memory dump is included; you need your own copy. The recordings are lists of buttons. The page names a few addresses and instructions. The picture [contra/ending.png](contra/ending.png) was made with the running game; the license does not cover the game's graphics in it. Contra is a trademark of its owner. The name is used only to say what the result is about.

## Tempest

**The emulator** in `tempest/search/engine` (`core.h`, `ops.h`, `load.h`) was written for this project after source files of [MAME](https://github.com/mamedev/mame) 0.289; the mathbox and the vector generator follow MAME's code step by step. These files are under the BSD-3-Clause license; their copyright holders are Brad Oliver, Bernd Wiebelt, Allard van der Bas, Eric Smith, Mathis Rosenhauer, Juergen Buchmueller, Olivier Galibert and Aaron Giles. The list of files with their holders, the conditions and the disclaimer are in [tempest/search/engine/LICENSE-MAME.txt](tempest/search/engine/LICENSE-MAME.txt).

**Read, not copied.** Atari's program text at [historicalsource/tempest](https://github.com/historicalsource/tempest), the [disassembly by tcottrill](https://github.com/tcottrill/Tempest-Full-Disassembly-and-C-Port) and Rob Hogan's [TempestVsTempest](https://github.com/mwenge/TempestVsTempest) helped us to understand the game. The page names who found what about the bug.

**The game.** No ROM, disassembly or memory dump is included; you need your own copy. The recordings are lists of inputs, and `tempest/programs.txt` has only our own programs. They use addresses in the game, among them those of 11 letters and the space. Two pictures, [tempest/text.png](tempest/text.png) and [tempest/spikes.png](tempest/spikes.png), were made with the running game; the license does not cover the game's graphics and letter shapes in them. Tempest is a trademark of its owner; the name is used only to say what the result is about.

## Dragster

**The rules of Dragster**, from [c0ntracode/dragster-breakdown](https://github.com/c0ntracode/dragster-breakdown), MIT licence. `dragster/Dragster/Rules.lean` is a transcription into Lean of that project's
`docs/FINDINGS.md` and `dragster/model.py`, with two corrections. `dragster/tools/gen_cert.py`, `gen_best.py` and `measure.c` state the same rules again, and the tables in `dragster/Dragster/Cert/` were computed with them.

> MIT License
>
> Copyright (c) 2026 c0ntra
>
> Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including
> without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to
> the following conditions:
>
> The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.
>
> THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN
> NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE
> SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

**One statement in `dragster/CartridgeRuns/Result.lean`** (`Claim`, `clockAsWritten`, `clockAsMeant`) restates in Lean, for our model, what
[finegeometer/coq-atari-emulator](https://github.com/finegeometer/coq-atari-emulator) states in Coq. No Coq code was copied. We saw no licence in that repository on 24 December 2026.

**The game.** No ROM is included; you need your own copy for the check. Dragster is a trademark of its owner; the name is used only to say what the theorem is about.

## Game Boy Tetris

**Read, not copied.** The model was written from Pan Docs and from published tests (mooneye, gbmicrotest, SingleStepTests). The tests are not included; the scripts in `gameboy-tetris/tools` build them from their authors' sources, which you fetch yourself. The disassembly kaspermeerts/tetris was a reading aid.
`gameboy-tetris/tools/boot_timing.py` adds up how long the start-up program of the Game Boy takes. It has none of that program's bytes.

**The game.** No ROM is included; you need your own copy for the check. The movie is a list of button presses; the two tables were measured by running the game and contain waiting times and positions, no bytes of the game. `gameboy-tetris/demo/mkdemo.py` writes a small game that was made for this project.
Game Boy and Tetris are trademarks of their owners. The names are used only to say what the theorem is about.

## Donkey Kong 22-6

**Written after MAME.** The model and our emulator (`tools/search/donkey-kong-emulator`) were written for this project; the hardware behaviour in them follows MAME's `dkong.cpp`, `dkong.h`, `dkong_v.cpp` (Couriersud), `i8257.cpp` (Curt Coder, Carl) and `mcs48.cpp`, `mcs48.h` (Dan Boris, Mirko Buffoni, Aaron Giles, Couriersud), all BSD-3-Clause, see [LICENSE-MAME.txt](tools/search/donkey-kong-emulator/LICENSE-MAME.txt). SingleStepTests were used for tests and are not included. The disassembly furrykef/dkdasm was a reading aid.

**The game.** No ROM is included; you need your own copy for the check. The two recordings contain inputs, no bytes of the game. Donkey Kong is a trademark of its owner; the name is used only to say what the results are about.

## Donkey Kong, the first screen

**Known before us.** The idea of staying on the first screen, and the way to hold the barrels back, were named by Jeffw in 2013; Kosmic tried it in 2025, and the way is also described in [pastebin.com/WXR5iy7t](https://pastebin.com/WXR5iy7t); see [the README](donkey-kong-score/README.md#what-is-not-ours). No text or program of theirs is here.

**The emulator** of the searches is the one of [Donkey Kong 22-6](#donkey-kong-22-6), written after MAME.

**The drawing of the board**, Nintendo TKG4-13 (sheets CPU and VIDEO), was read [at the Internet Archive](https://archive.org/details/arcademanual_Donkey_Kong_Schematics_TKG4) for the model in `donkey-kong-score/loop/real.cpp`. No part of it is here.

**The game.** No ROM is included. The movies contain inputs, and the list of awards contains points and frame numbers; none of them has bytes of the game. Donkey Kong is a trademark of its owner; the name is used only to say what the result is about.

## Punch-Out!!

**The Punch-Out!! movie** `punch-out/movies/punch-out-real-time.bk2` is a changed version of [NES Mike Tyson's Punch Out!! (USA)](https://tasvideos.org/4226M) by McHazard ([submission 6741S](https://tasvideos.org/6741S)). TASVideos says of itself: "All content on the site is under the Creative Commons
Attribution 2.0 license" ([site licence](https://tasvideos.org/SiteLicense), read on 24 December 2026; [the licence](https://creativecommons.org/licenses/by/2.0/)). The buttons up to picture 30,600 are McHazard's without a change. From there on we changed them: the ends of the second fights against Piston Honda (after an idea that p0008874 described) and against Don Flamenco are new, and the other later fights are McHazard's
with adapted buttons. The author line in the file says so. McHazard has not endorsed the change.

**The game.** No ROM is included. The movie is a list of button presses. Mike Tyson's Punch-Out!! is a trademark of its owner; the name is used only to say what the result is about.

## Punch-Out!!, the fight against Tyson

**Named, not copied.** The times of others on the page are quoted from the pages that it links. The published fight by McHazard was played for comparison and is not in that folder. The search, the second program and their two emulators are our own.

**The game.** No ROM is included. The search builds its program from your own copy of the game; the folders `build/` and `local/` then hold parts of it, and git ignores them.

## Barnstorming

**The two Barnstorming movies** in `barnstorming/runs/` started from the [published run](https://tasvideos.org/7518S) by ShesChardcore and MrWint. The content of TASVideos is under
[CC BY 2.0](https://creativecommons.org/licenses/by/2.0/). Our movies were changed by a search; stretches of the key presses are still the same, the longest 46 and 66 frames.

**The game.** No ROM is included; you need your own copy for the check. Barnstorming is a trademark of its owner; the name is used only to say what the theorem is about.

## Pole Position

**Used, not copied.** That MAME 0.289 adds wrongly was found and corrected by tpaxia: [the change in MAME](https://github.com/mamedev/mame/pull/15866), [the measurements](https://github.com/tpaxia/z8000_test) and [z8000_emu](https://github.com/tpaxia/z8000_emu). We compared our adding with them. Their code and data are not here; `pole-position/search/dabtest.py` has the corrected rule, written again.

**Written after MAME.** Our Z8002 emulator (`pole-position/search/emulator`) was written for this project; its behaviour follows MAME's z8000 files, and the clock counts in `cycles.inc` are numbers from MAME's `z8000tbl.hxx` (Juergen Buchmueller, Ernesto Corvi), BSD-3-Clause, see [LICENSE-MAME.txt](pole-position/search/emulator/LICENSE-MAME.txt).

**The game.** No ROM is included. One picture ([pole-position/end-screen.png](pole-position/end-screen.png)) shows the screen of the game; the license does not cover the game's graphics in it. The other files contain inputs, settings and the numbers of our own model. Pole Position is a trademark of its owner; the name is used only to say what the result is about.

## NES Tetris

**Read, not copied.** The emulator and the model were written from public descriptions and tests: the NESdev wiki, SingleStepTests and visual6502.org. The disassemblies CelestialAmber/TetrisNESDisasm and ejona86/taus were on the PC; our notes do not say how far they were used. Published tests are not included.

**The game.** No ROM is included; you need your own copy for the check. Tetris is a trademark of its owner; the name is used only to say what the theorem is about.
