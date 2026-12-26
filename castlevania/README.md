# Castlevania (NES): from stage 5 straight to the ending, last button after 2:36.03

![Four pictures. Stage 5 with Simon among suits of armor; a black screen; the castle on its hill in the evening light; the castle in ruins with the words THANK YOU FOR PLAYING](ending.png)

**Tool-assisted: the last button is pressed 2 minutes and 36.03 seconds after power-on, 1 minute and 58.4 seconds sooner than in the fastest run we know of, and the whole ending follows.** In stage 5 the game gets more to do than fits into one frame and loses its place. Then the buttons of the two controllers run as a tiny program of four bytes, and it lands in the game's own ending: the castle falls, all pages of the credits come, THANK YOU FOR PLAYING, and the second quest begins.

**The first 9,000 of its 9,377 frames are the work of eien86, sharkface and Challenger**, button for button, from [their run in 4:34.431](https://toolassisted.run/runs/M100196/) ([video](https://www.youtube.com/watch?v=mFppQaFcnOc)), which was the fastest one we know of. The crash that we use was also found and used before us, by sharkface and eien86; they named a jump to the credits as an idea, too. Ours are the last 377 frames and the way from the crash through the controllers to the ending.
Their run is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and so are our two recordings ([what we changed](recordings/LICENSE.txt)). They have not endorsed the change.

**Status: TESTED**, in BizHawk 2.11.1 and Mesen 2.1.1, from power-on ([in Mesen in 1 of 7 start phases](#limits)). Both runs are timed in the same way, as the rules for theirs say: up to the last button, and the credits have to be shown. That is 16,493 frames for theirs and 9,377 for ours, at 60.0988 frames a second.

## How it works

**1. Too much on the screen.** Sixty times a second the console interrupts the game to draw the next picture. In frame 9,377 there are so many enemies and objects that the game has not finished the frame before. It then does only what is urgent, and that includes the music.

**2. The wrong part of the cartridge.** The console sees only a part of the cartridge at once, and the game switches between the parts. At this moment the part with the enemies is in place, not the one with the music. So the call for the music, to `$838A`, finds other bytes there, which mean "jump to the address that you read at `$2004`". That is a port of the picture chip. The processor reads `02 02` there and jumps to `$0202`.

**3. The list of figures runs as a program.** At `$0202` the game keeps the list of what is drawn: the place, shape and color of every figure. The processor runs these numbers as instructions. Up to here this is the known crash; in the earlier runs these instructions skip stages.

**4. A way out to the controllers.** We play stage 5 so that an enemy puts the byte `40` in the right place of the list. For the picture chip it means "draw this figure mirrored", for the processor "return from an interruption". No interruption is there to return from, so the processor takes the wrong bytes for its way back and goes to `$00C0`. From there it runs through memory that is mostly zero, up to the four bytes where the game keeps the buttons.

**5. Four bytes from two controllers.** One byte stands for eight buttons: Right 1, Left 2, Down 4, Up 8, Start 10, Select 20, B 40, A 80, in hexadecimal. The first two bytes are the buttons newly pressed on controller 1 and 2, the other two all that are held.

| frame | controller 1 | controller 2 | in the memory | what the processor makes of it |
|---:|---|---|---|---|
| 9,374 to 9,376 | Left | Left A | | nothing yet. These buttons are held early, so that they do not count as new in the next line |
| 9,377 | Up Left Select | Up Left Select A | `28 28 2A AA` | `PLP` `PLP` `ROL` `TAX`: drop two bytes from the stack, turn the number FE into FC, and copy it |

**6. Into the ending.** With these numbers the processor runs on through the stack, until a "return" takes it to `$C7C8`. This is in the middle of the game's own routine that loads the ending. It loads the pictures, and from frame 9,381 on the game is in its ending. Nobody presses anything any more. The last page comes in frame 13,121 and the second quest in frame 13,424.

## See it yourself

You need [BizHawk](https://github.com/TASEmulators/BizHawk/releases/tag/2.11.1) **2.11.1** and your own copy of Castlevania (USA), the first revision. The game is not included. Without its 16-byte header the file has the SHA-1 `ee09b857c90916edd92a20c463485a610b0a76fd`. In this folder, on Windows in Git Bash with paths like `C:/...`:

```sh
export BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/castlevania.nes
sh play.sh watch NEWFOLDER            # from power-on at normal speed: 2:36 to the last button, then a minute of ending
sh play.sh watch NEWFOLDER 9000       # fast up to frame 9,000, where our buttons begin
sh play.sh check NEWFOLDER            # fast; ends with OK or FAILED and saves pictures
sh play.sh check NEWFOLDER control    # a control, which must end with FAILED
```

`NEWFOLDER` is a folder that does not exist yet. A check takes about a minute and a half on our PC. It reads the memory of the game, prints the four button bytes and when the ending, its last page and the second quest begin, and compares the text on the screen at five moments of the ending. It never writes to the memory. You can also open [ending.bk2](recordings/ending.bk2) in BizHawk by hand; it has empty frames at the end, so that the ending plays out.

## What was checked

| check | result |
|---|---|
| the recording in BizHawk, from power-on, by the agent that found the way | the whole ending |
| the same by the coordinating agent, in its own copy of BizHawk, with pictures of all pages | the same, and the second quest in frame 13,424 |
| the same by the agent that wrote this page, with `play.sh check` | `OK` |
| the recording in Mesen 2.1.1, from power-on, in 7 start phases | the whole ending in 1 of them, the one that matches BizHawk, with the second quest in the same frame, 13,424. The other six leave the path early in play, long before the crash |
| the recording in our changed copy of `tools/clocked`, a small emulator of [ratnes](https://github.com/mikolalysenko/ratnes), from power-on, in 24 start phases | the whole ending in 3 of them. The original stops at the crash; among other things we had to add what the picture chip answers at `$2004` while it draws |
| the buttons of controller 1 beside those of the 4:34.431 run, line by line | the same in frames 1 to 9,000 |
| the instructions of the last frame, written down while BizHawk played | the way described above |
| control: without Up on controller 1 in frame 9,377 | `FAILED`: the game hangs, and no ending comes |

## Limits

- **Another kind of run than playing the game through.** It skips everything after stage 5, Dracula too. The 4:34.431 run skips stages as well, from 7 to 18, but it does fight Dracula.
- **It depends on very exact timing.** The jump in step 2 reads the picture chip while the chip draws line 41, and it goes to the right place only at two neighbouring dots of that line. The processor and the picture chip can start in different phases, and most of them do not fit: see Mesen and ratnes above. When we changed the phase by hand in Mesen shortly before the crash, the ending came in 1 or 2 of 6.
- **No real console was tried.** Whether one starts in the right phase, and whether its picture chip gives the same answer, is open. After that some things speak for it: the 133 instructions that run in the working memory touch no picture or sound register and no empty address, and the one kind among them that is unstable on real chips always gives 0 here (computed).
- **Two controllers.** The second one is used only in the last four frames. Opposite directions at once are pressed in 5 frames, none of them ours.
- **Only the American version, first revision.**
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## What was known before

On 26 December 2026 we searched the web in English, Japanese, Chinese and Spanish, GitHub, and the [public archive of toolassisted.run](https://github.com/ToolAssisted-run/archive). We found no earlier jump to the ending in a cartridge version of Castlevania, and no tool-assisted run faster than the 4:34.431 by eien86, sharkface and Challenger.

**The crash itself** stands in the [NESdev wiki](https://www.nesdev.org/wiki/Game_bugs), for the first American revision: too many figures, and then the wrong part of the cartridge at the interruption.

**Running code in this game is not new, and buttons as a part of it are not either.** In May 2024 SBDWolf [reached the credits of the Disk System version that way](https://pastebin.com/75tbpnLJ): names and numbers of lost games in the save data are the program, and it ends with a jump to the credits whose first two bytes are the buttons held on controllers 1 and 2. SBDWolf also looked through the cartridge versions, not very rigorously by their own words, and found none that could be used. In 2026 sharkface and eien86 used the list of figures as code to skip stages on the cartridge. What is ours is the way to the ending in the cartridge version, from stage 5 and without save data.

We did not search TASVideos, speedrun.com, tcrf.net or Reddit directly.

## How it was made

An emulator of our own played on from frame 9,000 of the 4:34.431 run and looked for crashes of this kind that reach the buttons. For about 290 of them a program then tried all 1,366,875 combinations of buttons that two controllers can give there. It counts only because BizHawk plays it from power-on. The programs are in [search](search/README.md).

A project by jfulfo and Claude. jfulfo chose the direction, supplied their own copy of the game and made the decisions. Claude, an AI model by Anthropic working as several agents, found the way from the crash to the ending, wrote the emulator and the searches, and made the last 377 frames, the tests and this text. The project is independent: Anthropic, Konami, the makers of BizHawk and the authors of the earlier runs have nothing to do with it.
