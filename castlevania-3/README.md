# Castlevania III (NES): from the clock tower straight to the ending, last button after 8:08.58

![Four pictures. Block 2-04 in the clock tower with Trevor; a room of wrong pieces that does not exist in the game; Trevor and Grant on a cliff, with the story text; the words THANK YOU VERY MUCH FOR PLAYING](ending.png)

**Tool-assisted: from a new game, the last button is pressed 8 minutes and 8.58 seconds after power-on, 5 minutes and 57.1 seconds sooner than in the fastest tool-assisted run we know of, and the whole ending follows.** In the second stage Trevor and Grant leave the clock tower through a staircase, into rooms that do not exist. A broken candle there makes the game run its own memory as a program, buttons included, and it lands in the game's ending: the castle falls, the story is told, the cast appears, THANK YOU VERY MUCH FOR PLAYING.

**The way out of the stairs is not ours; players have known it since 2007 at the latest** ([more below](#what-was-known-before)). That fastest run uses it too: [14:05.691 by zggzdydp and scrimpeh](https://www.youtube.com/watch?v=tW0LiSZqpzs) (2026) jumps from stage 4 to stage A, and there it goes into rooms of wrong pieces once more and beats Dracula in them. Ours are the candle, the jump to the ending, and every button in this recording.

**Status: TESTED**, in BizHawk 2.11.1 and Mesen 2.1.1 ([there in 1 of 7 start phases](#limits)), from power-on. We count up to the last button: frame 29,363, at 60.0988 frames a second. The 14:05.691 is counted in the same way, from power-on to the last button: its movie has 50,825 frames.

## How it works

**1. To the clock tower, and Grant.** A new game, stage 1, then the upper way. Grant is the boss there; beaten, he comes along. In block 2-04 the way down begins (frame 24,225).

**2. One death on purpose.** The jump to the ending does not need it. It is there because our way was worked out from the state after a death; without it the run would be at most about 250 frames shorter (computed).

**3. Out of the stairs.** Where the picture scrolls up and down, Trevor goes a few steps down a staircase and climbs back and forth across the edge at which the picture scrolls. That moves him a few pixels sideways, until he no longer stands on the steps. Then he climbs up beside the staircase, through the air and the wall, and leaves the room at the top. This is the known part.

**4. Rooms that do not exist.** The game simply counts the room up and looks for its plan behind the end of its table. What stands there is partly program, partly the memory in which the game is working at that moment. So the rooms are made of wrong pieces, and enemies and candles come from numbers that mean something else. The recording goes through the numbers 3, 4, 9, A, 9, A, E, F, 10 and F, in hexadecimal; the real room before them has the number 2.

**5. The candle.** In the last of these rooms Grant, who has taken over from Trevor, stands next to a candle and breaks it. When a candle breaks, the game notes it, so that it does not come back: it sets a bit in a small table. Which bit, and where, it looks up by the column in which the candle stands, in two lists of 32 entries. This candle stands in column 124. Far behind the lists the game finds `FF` both times, and so it sets all bits at `$01EF`. That is not the table; the processor has just put there the address to which it must return. The address becomes `FFFF`, and the processor goes on one behind it: at `$0000`, the beginning of the memory.

**6. The memory runs as a program.** There the game keeps the numbers it is working with. The processor runs them as instructions. One of them calls a routine of the game that happens to come back with the number `0C` in the register X. Then come three bytes in which the game keeps the buttons: those newly pressed on controller 2, all that are held on controller 1, all that are held on controller 2. One byte stands for eight buttons: Right 1, Left 2, Down 4, Up 8, Start 10, Select 20, B 40, A 80, in hexadecimal.

| frame | controller 1 | controller 2 | in the memory | what the processor makes of it |
|---:|---|---|---|---|
| 24,219 to 29,206 | Start, beside the buttons of play | | | nothing yet. Start is pressed while the room changes, when the game does not look, and stays held for a while, because a new Start would pause the game |
| 29,363 | Down Left A | Up Start | `18 86 18` | `CLC`, `STX $18`: write the number in X, `0C`, to `$18` |

**7. Into the ending.** The byte at `$18` says what the game is doing: `04` is a stage, `0C` is the ending. A few bytes later stand the number of the room, `0F`, and the score, 012040, as `40 20 01`. Both had to be right too: room and `40` belong to an instruction that does no harm, and `20 01 00` means "call `$0001`", so a part of the memory runs a second time. There it meets a `40`, for the processor "return from an interruption", and goes back into the game's own program. The game goes on as if nothing had happened, only that it is now in its ending. Nobody presses anything any more.

## See it yourself

You need [BizHawk](https://github.com/TASEmulators/BizHawk/releases/tag/2.11.1) **2.11.1** and your own copy of Castlevania III: Dracula's Curse (USA). The game is not included. Without its 16-byte header the file has the SHA-1 `23c4dafcc17fa75e8d682931702277659cd59735`. In this folder, on Windows in Git Bash with paths like `C:/...`:

```sh
export BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/castlevania3.nes
sh play.sh watch NEWFOLDER            # from power-on at normal speed
sh play.sh watch NEWFOLDER 24225      # fast up to frame 24225, where the way down begins
sh play.sh check NEWFOLDER            # fast; ends with OK or FAILED and saves pictures
sh play.sh check NEWFOLDER control    # a control, which must end with FAILED
```

In [Mesen](https://github.com/SourMesen/Mesen2/releases/tag/2.1.1) **2.1.1**, without a window:

```sh
export MESEN=/path/to/Mesen.exe ROM=/path/to/castlevania3.nes
sh mesen.sh check NEWFOLDER           # start phase 26/7; ends with OK or FAILED and saves pictures
sh mesen.sh check NEWFOLDER control   # the control, which must end with FAILED
```

`NEWFOLDER` is a folder that does not exist yet. A check takes about three minutes on our PC, in either emulator. It reads the memory of the game, prints every room, the button bytes and when the ending and its last page begin, and compares the text on the screen at five moments of the ending. It never writes to the memory. You can also open [ending.bk2](recordings/ending.bk2) in BizHawk by hand; it has empty frames at the end, so that the ending plays out.

## What was checked

| check | result |
|---|---|
| the recording in BizHawk, from power-on, by the agent that found the way | the whole ending |
| the same by the coordinating agent, in its own copy of BizHawk, with pictures | the same, and the last page in frame 38,192 |
| the same by the agent that wrote this page, with `play.sh check` | `OK`, and the last page in the same frame |
| the recording in Mesen 2.1.1, from power-on, in 7 start phases | the whole ending in 1 of them, 26/7, with the last page in frame 38,193, one later than in BizHawk. In the other six Trevor dies long before the candle, and no ending comes |
| the same phase by the agent that wrote this page, with `mesen.sh check` | `OK` |
| the instructions of the last frame, written down while BizHawk played | the way described above |
| control: without Up on controller 2 in frame 29,363 | `FAILED` in both emulators: no ending comes |

## Limits

- **Another kind of run than playing the game through.** It skips everything after the clock tower, Dracula too.
- **The ending is a little damaged.** Two stray letters, an "a" and a "b", stand in the picture up to the title, and one line of the cast, below "AND STARRING", is broken.
- **It depends on very exact timing.** The random number of the game is counted in the time that each frame leaves over, and the two emulators already differ there by a hair; the buttons were chosen so that both play the same game. The processor and the picture chip can also start in different phases. In Mesen we tried 7 of them, and the recording works in 1; the script sets this phase and the clock of the sample player at the reset and starts with an empty memory; after that it only presses buttons. No real console was tried.
- **Two controllers.** The second one is used in one frame only, the last. Opposite directions are never pressed at once.
- **Not polished.** Our program searched each room for between 25 seconds and 8 minutes, so a faster way is likely.
- **Only the American version.**
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## What was known before

On 26 December 2026 we searched the public toolassisted.run archive, YouTube (through web search), GitHub, the Castlevania speedrunning wiki and the web in English, Japanese, Chinese and Spanish. We found no tool-assisted run from a new game faster than 14:05.691 (zggzdydp and scrimpeh, March 2026), and no earlier jump to the ending or code execution in this game. We have read the authors' [notes on the 14:05.691](https://tasvideos.org/10249S), which mention no such jump. We could not read the rest of TASVideos, speedrun.com, tcrf.net, Reddit, GameFAQs or Bilibili.

**The stairs trick is not ours, and we do not know who found it.** The earliest description that we found is "Hidden Worlds Glitch" on [David Wonn's page](https://web.archive.org/web/20070421114923/http://davidwonn.kontek.net/nes.html) (copy of 2007), sent in by Flying Omelette, who did not claim to have found it. ThomasMLittle showed [the warp to stage A](https://www.youtube.com/watch?v=OgtZ62hqRZw) in a run in 2013. KarmaJolt showed in 2020 that [Trevor alone can leave the stairs](https://www.youtube.com/watch?v=pf05MNH9VSw) by climbing back and forth, the way that we use.

## How it was made

An emulator of our own, compared with BizHawk byte by byte, searched room by room. It pressed random buttons, remembered the fastest way to every place, and went on from there. The agents chose the route and said which exits not to take. For the first half it played about 180 million frames. A last search looked for buttons with which BizHawk and Mesen play the same game; it used Select, which does nothing while Trevor is alone but moves the random number. The recording counts only because these two emulators play it from power-on.

A project by jfulfo and Claude. jfulfo chose the direction, supplied their own copy of the game and made the decisions. Claude, an AI model by Anthropic working as several agents, found the way from the rooms behind the stairs to the ending, wrote the emulator and the searches, and made the recording, the tests and this text. The project is independent: Anthropic, Konami, the makers of BizHawk and the authors of the earlier runs have nothing to do with it.
