# Contra (NES): from the first level straight to the ending, 58 seconds after power-on

![Four pictures. Level 1: a player stands in the water below a cliff and shoots straight up, two bullets are in the air; a little later, both players in the water, one soldier in the air and several on the cliff; a helicopter over an exploding island; the words CONGRATULATIONS! YOU'VE DESTROYED THE VILE RED FALCON AND SAVED THE UNIVERSE. CONSIDER YOURSELF A HERO.](ending.png)

**Tool-assisted: in the first level, long before its boss, the game jumps to its ending, and the whole ending follows. The last button is pressed 58.00 seconds after power-on.** The bullets do it. Where they flew is a row of numbers in the game's memory, and the players shoot so that these numbers are a small program. Then there is so much to do on the screen that the game loses its place, and the processor runs the bullets.

**The jump to the ending in this game is not ours first.** Cattn published [contra-ace](https://github.com/Cattn/contra-ace) earlier on the same day, 26 December 2026: from the first boss to the ending, 1:16 after power-on, by another glitch. There the game goes on with the wrong part of the cartridge when the boss dies, and the buttons are the instruction. Ours was found without knowing how that one works. What is ours is this other glitch, which needs no boss and comes about 18 seconds earlier.

**Status: TESTED**, from power-on, in BizHawk 2.11.1 and in Mesen 2.1.1, there in 1 of 7 start phases ([why](#limits)). The last button is in frame 3,486 and the ending begins in frame 3,487, at 60.0988 frames a second.

The fastest tool-assisted run that we know of plays the game through, in [8:36.57 with two players](https://www.youtube.com/watch?v=ah8Z7BIgleQ) (Mars608 and aiqiyou, 2022). This is another kind of run.

## How it works

**1. A program made of bullets.** The game notes for every bullet how far to the right it is, one number for each. When a bullet is gone, its number stays until the next one takes the place. A shot straight up does not move sideways, so it leaves exactly the column from which it was fired. Player 1 has the machine gun, whose bullets use the first six places, and shoots from the right columns, in the right order: each salvo is shorter than the one before and leaves the last numbers alone.

| frame | the six places, in hexadecimal | the shots |
|---:|---|---|
| 2,383 | `B1 B1 B1 B1 B1 C0` | one to the right, which ends in column `C0` |
| 2,469 | `A0 A0 A0 A0 A0 C0` | five straight up |
| 2,627 | `4C 4C 4C 4C A0 C0` | four straight up |
| 2,799 | `18 18 18 4C A0 C0` | three straight up |
| 2,939 | `17 E6 18 4C A0 C0` | one up and to the right, which leaves the picture in column `E6` |

The last five are two instructions of the processor. `E6 18` adds one to the byte at `$18`, which says what the game is doing: 5 is play, 6 is the ending. `4C A0 C0` jumps to `$C0A0`, back into the game.

**2. Too much to do.** Sixty times a second the picture chip interrupts the processor, and the game does all its work for one frame. If that takes too long, the game notices and skips a frame; that is the well-known slowdown. But at the very end of its work it says "finished" first and goes back a moment later. An interruption in between, in 26 of the 29,780 clock steps of a frame, starts the next frame on top of the old one, and the old one stays unfinished. Soldiers, bullets, steps and turns of both players are timed so that this happens 16 times in a row, from frame 3,472 to 3,487.

**3. The game writes over its own way back.** Every unfinished frame leaves 5 to 7 bytes on the stack, where the processor keeps the addresses to which it must return. After 16 of them the stack is 99 bytes deeper than usual, and reaches a place that the game uses for something else: the number of the screen in the level, for the soldiers that run in. The players are on screen 3. The game writes this 3 into a return address, `$C09F`, and makes it `$039F`. The processor goes on one behind it, at `$03A0`, in the list of the bullets.

**4. The bullets run.** That list is mostly zeros. A zero is an instruction too: it calls a routine that, in this game, returns at once, and it skips the byte after it. So the processor slides through the list, over a few other numbers that do no harm, and arrives at the five bytes. The 5 becomes a 6, and the game goes on where it was. It ends its unfinished frames one after the other, and then it is in its ending: the helicopter leaves, the island explodes, the thanks, the staff, PRESENTED BY KONAMI.

## See it yourself

You need [BizHawk](https://github.com/TASEmulators/BizHawk/releases/tag/2.11.1) **2.11.1** and your own copy of Contra (USA). The game is not included. Without its 16-byte header the file has the SHA-1 `979494e7869ac7ab4815fdbd1dc99f893f713fbf`. In this folder, on Windows in Git Bash with paths like `C:/...`:

```sh
export BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/contra.nes
sh play.sh watch NEWFOLDER                  # from power-on at normal speed
sh play.sh watch NEWFOLDER 2300             # fast up to frame 2300, just before the first of the shots
sh play.sh check NEWFOLDER                  # fast; ends with OK or FAILED and saves pictures
sh play.sh check NEWFOLDER control-shot     # a control, which must end with FAILED
sh play.sh check NEWFOLDER control-byte     # the other control, which must end with FAILED
```

The same recording in [Mesen](https://github.com/SourMesen/Mesen2/releases/tag/2.1.1) **2.1.1**, without a window:

```sh
export MESEN=/path/to/Mesen.exe ROM=/path/to/contra.nes
sh mesen.sh check NEWFOLDER                 # start phase 26/7; ends with OK or FAILED and saves pictures
sh mesen.sh check NEWFOLDER control-shot    # the controls work here too
```

`NEWFOLDER` is a folder that does not exist yet. A check takes about a minute on our PC. It reads the memory of the game, prints the six numbers and when the ending and its last page begin, and compares the picture memory at five moments of the ending. It never writes to the memory. You can also open [ending.bk2](recordings/ending.bk2) in BizHawk by hand; it has empty frames at the end, so that the ending plays out.

## What was checked

| check | result |
|---|---|
| the recording in BizHawk, from power-on, by the agent that found the way | the whole ending |
| the same by the coordinating agent, in its own copy of BizHawk, with pictures | the same; the ending begins in frame 3,487 |
| the same by the agent that wrote this page, with `play.sh check` | `OK`; the last page begins in frame 8,681 |
| the same in Mesen 2.1.1, from power-on, in 7 start phases, by the finding agent and by the one that wrote this page | the whole ending in 1 of them, 26/7, in the same frames and with the same picture memory as in BizHawk. In the other six no ending comes |
| every instruction from frame 3,485 to 3,489, written down while BizHawk played | the way described above |
| control: without the last shot, B on controller 1 in frame 3,486 | `FAILED`, in Mesen too: the frame is finished in time, and the game goes on in level 1 |
| control: without the third shot of `18`, B on controller 1 in frame 2,799 | `FAILED`, in Mesen too: the `18` is missing, and from there on the game takes another way |
| one button changed in one frame, from frame 3,440 to the end, 651 ways, in our own emulator | 411 still reach the ending, 240 do not |

## Limits

- **It depends on very exact timing.** The processor and the picture chip can start in different phases. In Mesen we tried 7 of them, and the recording works in 1; the script sets this phase and the clock of the sample player at the reset and starts with an empty memory; after that it only presses buttons.
- **No real console was tried.** On its way through the bullets the processor also runs three undocumented instructions.
- **Another kind of run than playing the game through.** It skips everything after the first part of the first level, all bosses too.
- **A few figures of level 1 stay in the pictures of the ending:** the medals, parts of the players and a bullet.
- **Two controllers, two players, and the code for 30 lives** on the title screen. Opposite directions are never pressed at once.
- **Only the American version.**
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## What was known before

- **The jump to the ending:** [contra-ace](https://github.com/Cattn/contra-ace) by Cattn, see above. By its description it reaches the ending in frame 4,591, in BizHawk and in Mesen. We have read the description and not played the recording. We learned of it when our search was already running: by buttons alone the processor had already landed in the list of the bullets, but no ending had come yet. From then on the agent that searched knew that contra-ace exists, and did not open it.
- **Others who searched:** [ratnes](https://github.com/mikolalysenko/ratnes/blob/main/runs/README.md), by Mikola Lysenko, has listed a search for a jump from level 1 to the credits of Contra since 25 December 2026, without a finished run when we last looked, on 26 December.
- **Unfinished frames that pile up on the stack** had led to an ending before: in the runs of The Legend of Zelda on the same page, public a day before ours, the controllers hold the game up until its frames nest so deeply that the stack wraps round and the game lands in its ending. We did not use them.
- **Playing the game through:** by Cattn's description the 8:36.57 is on the Japanese version.
- **How the game is built:** the [commented disassembly by vermiceli](https://github.com/vermiceli/nes-contra-us) helped us to read the game.
- On 26 December 2026 we also searched the web, YouTube (through web search) and GitHub, and found no other jump to the ending. We did not search TASVideos, speedrun.com, tcrf.net or Bilibili directly.

## How it was made

An emulator of our own, compared with BizHawk byte by byte, played the first level again and again. One search looked for the shots that write the five bytes. A second one took the moments with the most to do, tried button after button to make one more frame overlap, and kept the best ones; its last series tried about 1,145 million frames in two hours. The recording counts only because emulators by others play it from power-on. The programs are in [search](search/README.md).

A project by jfulfo and Claude. jfulfo chose the direction, supplied their own copy of the game and made the decisions. Claude, an AI model by Anthropic working as several agents, found the way, wrote the emulator and the searches, and made the recordings, the tests and this text. The project is independent: Anthropic, Konami, the makers of BizHawk and Mesen, Cattn and the authors of the earlier runs have nothing to do with it.
