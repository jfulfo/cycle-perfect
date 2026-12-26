# Castlevania III (NES): from the clock tower straight to the ending, last button after 7:11.76

![Four pictures. Trevor on a staircase in the clock tower; Trevor with his whip beside a candle, in a room of wrong pieces that does not exist in the game; Trevor on a cliff, looking at Dracula's castle; the words THANK YOU VERY MUCH FOR PLAYING](ending.png)

**Tool-assisted: from a new game, the last button is pressed 7 minutes and 11.76 seconds after power-on, and the whole ending follows.** In the second stage Trevor leaves the clock tower through a staircase, into rooms that do not exist. A broken candle there makes the game run its own memory as a program, buttons included, and it lands in the game's ending: the castle falls, the story is told, the cast appears, THANK YOU VERY MUCH FOR PLAYING.

**This is not the fastest way through the game, and running the buttons as a program here is not ours first.** In October 2024 scrimpeh published a [tool-assisted recording](https://www.youtube.com/watch?v=B3HiJJ_jZSQ) that completes a new game in 1:12.83, about six minutes sooner than ours: it leaves the rooms at the first staircase, runs the buttons as a program, opens the hidden stage select with them, goes to Dracula and wins the fight. scrimpeh also named a jump to the credits as perhaps possible, tried it, and wrote down what stands in the way ([more below](#what-was-known-before)).

**The way out of the stairs is not ours either;** players have known it since 2007 at the latest. What ours adds: the game goes straight to its ending, without the stage select and without the fight against Dracula, by another fault, a candle; and one of our two recordings works in a second emulator too. Every button in them is our own.

The fastest run from a new game that we know of without running memory as a program is [14:05.691](https://www.youtube.com/watch?v=tW0LiSZqpzs) by zggzdydp and scrimpeh (2026). It leaves the stairs too, jumps from stage 4 to stage A, and beats Dracula in rooms of wrong pieces.

**Status: TESTED**, from power-on, in BizHawk 2.11.1 only ([why](#the-fast-recording)). A second recording, 7:18.38, takes the same way with another last part and works in BizHawk 2.11.1 and in Mesen 2.1.1 ([there in 1 of 7 start phases](#limits)). We count up to the last button: frame 25,948 in the fast one, 26,346 in the other, at 60.0988 frames a second. The 14:05.691 is counted in the same way, from power-on to the last button: its movie has 50,825 frames.

## How it works

This is the way of the recording for both emulators, 7:18.38, because more people can check it. [What the fast one does differently](#the-fast-recording) stands below.

**1. To the clock tower.** A new game, stage 1, then the upper way, up to block 2-03. Grant is the boss at its end. Trevor never meets Grant: the way out begins before the fight (frame 20,506).

**2. Out of the stairs.** Where the picture scrolls up and down, Trevor goes a few steps down a staircase and climbs back and forth across the edge at which the picture scrolls. That moves him a few pixels sideways, until he no longer stands on the steps. Then he climbs up beside the staircase, through the air and the wall, and leaves the room at the top. This is the known part.

**3. One death on purpose.** Behind the wall is a room of wrong pieces, and its upper door leads on to block 2-04. There Trevor loses a life (frame 21,892), and the game puts him back at a later place in 2-04, beside another staircase. He leaves that one in the same way.

**4. Rooms that do not exist.** The game simply counts the room up and looks for its plan behind the end of its table. What stands there is partly program, partly the memory in which the game is working at that moment. So the rooms are made of wrong pieces, and enemies and candles come from numbers that mean something else. From the real room 2 the recording goes through the numbers 3, 4, 9, A, E, F, 10 and 11, in hexadecimal, then a few times back and forth between 10, 11 and 12, and ends in 10.

**5. The candle.** There Trevor breaks a candle. When a candle breaks, the game notes it, so that it does not come back: it sets a bit in a small table. Which bit, and where, it looks up by the column in which the candle stands, in two lists of 32 entries. This candle stands in column 217. Far behind the lists the game finds `FF` both times, and so it sets all bits at `$01EF`. That is not the table; the processor has just put there the address to which it must return. The address becomes `FFFF`, and the processor goes on one behind it: at `$0000`, the beginning of the memory.

**6. The memory runs as a program.** There the game keeps the numbers it is working with. The processor runs them as instructions. One of them is a jump (`6C`), which takes its target from the list of figures on the screen and skips a few bytes; the next one leaves the number `0C` in the register A. Then come four bytes in which the game keeps the buttons: those newly pressed on controller 1 and on controller 2, then all that are held on controller 1 and on controller 2. One byte stands for eight buttons: Right 1, Left 2, Down 4, Up 8, Start 10, Select 20, B 40, A 80, in hexadecimal.

| frame | controller 1 | controller 2 | in the memory | what the processor makes of it |
|---:|---|---|---|---|
| 26,345 | nothing | Right B | | nothing yet. These two are pressed one frame early, so that they do not count as new in the next one; controller 1 is let go, so that all its buttons do |
| 26,346 | Down Right A | Up Right Start B | `85 18 85 59` | `STA $18`, `STA $59`: write the number in A, `0C`, to `$18` and to `$59` |

**7. Into the ending.** The byte at `$18` says what the game is doing: `04` is a stage, `0C` is the ending. A few bytes later stand the number of the room, `10`, the lives, `01`, and the score, 007470, as `70 74 00`. Run as instructions they do no harm: two jumps that are not taken, and a detour through a routine of the game. Then the processor meets a `40`, "return from an interruption", and goes back into the game's own program. The game goes on as if nothing had happened, only that it is now in its ending. Nobody presses anything any more.

## The fast recording

It is 398 frames, 6.6 seconds, shorter. It takes the same way through the same rooms, but it reaches the last one earlier, and there it breaks the candle while the picture has scrolled to a slightly different place. That place is one of the bytes of the program: `B9` above, `BB` here. `BB` makes the processor read from `$51BD`, an address at which this cartridge has nothing, and take the answer into its stack pointer. BizHawk answers `FF`, and all is well. The usual answer, and that of Mesen, is `50`: then the way back into the game is lost. In the same way it needs BizHawk's answer for the empty lines of the controller port, `E0` and not `40`. So it cannot work in Mesen, and we do not expect it to work on a console. The other recording goes well with both answers. The last buttons here: Up Start on controller 2 in frames 25,947 and 25,948, Down Right A on controller 1 in 25,948, for `85 00 85 18`.

## See it yourself

You need [BizHawk](https://github.com/TASEmulators/BizHawk/releases/tag/2.11.1) **2.11.1** and your own copy of Castlevania III: Dracula's Curse (USA). The game is not included. Without its 16-byte header the file has the SHA-1 `23c4dafcc17fa75e8d682931702277659cd59735`. In this folder, on Windows in Git Bash with paths like `C:/...`:

```sh
export BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/castlevania3.nes
sh play.sh watch NEWFOLDER                  # from power-on at normal speed
sh play.sh watch NEWFOLDER 20506            # fast up to frame 20506, where the way out begins
sh play.sh check NEWFOLDER                  # fast; ends with OK or FAILED and saves pictures
sh play.sh check NEWFOLDER control          # a control, which must end with FAILED
sh play.sh watch NEWFOLDER both 20506       # the recording for both emulators
sh play.sh check NEWFOLDER both             # its check, and with control-both its control
```

The recording for both emulators in [Mesen](https://github.com/SourMesen/Mesen2/releases/tag/2.1.1) **2.1.1**, without a window:

```sh
export MESEN=/path/to/Mesen.exe ROM=/path/to/castlevania3.nes
sh mesen.sh check NEWFOLDER                 # start phase 26/7; ends with OK or FAILED and saves pictures
sh mesen.sh check NEWFOLDER control         # the control, which must end with FAILED
```

`NEWFOLDER` is a folder that does not exist yet. A check takes three to four minutes on our PC. It reads the memory of the game, prints every room, the button bytes and when the ending and its last page begin, and compares the text on the screen at five moments of the ending. It never writes to the memory. You can also open [ending.bk2](recordings/ending.bk2) or [ending-both.bk2](recordings/ending-both.bk2) in BizHawk by hand; they have empty frames at the end, so that the ending plays out.

## What was checked

| check | result |
|---|---|
| the fast recording in BizHawk, from power-on, by the agent that found the way | the whole ending |
| the same by the coordinating agent, in its own copy of BizHawk, with pictures | the same, and the last page in frame 34,905 |
| the same by the agent that wrote this page, with `play.sh check` | `OK`, and the last page in the same frame |
| the same recording in Mesen 2.1.1, from power-on, in 7 start phases | no ending in any of them: the play goes another way long before the candle |
| **the recording for both emulators**, in BizHawk, by three agents in the same way | the whole ending, with the last page in frame 35,303 |
| the same in Mesen 2.1.1, from power-on, in 7 start phases | the whole ending in 1 of them, 26/7, with the last page in frame 35,303. In the other six no ending comes |
| the same phase by the coordinating agent, and by the agent that wrote this page with `mesen.sh check` | the whole ending; `OK` |
| the instructions of the last frame of both recordings, written down while BizHawk played | the ways described above |
| controls: each recording without Up on controller 2 in its last frame | `FAILED`: no ending comes, for the second recording in Mesen too |

## Limits

- **The fast recording works in BizHawk only**, for the reason [above](#the-fast-recording).
- **The one for both emulators depends on very exact timing.** The random number of the game is counted in the time that each frame leaves over, and the two emulators already differ there by a hair; the buttons were chosen so that both play the same game. The processor and the picture chip can also start in different phases. In Mesen we tried 7 of them, and the recording works in 1; the script sets this phase and the clock of the sample player at the reset and starts with an empty memory; after that it only presses buttons.
- **No real console was tried.**
- **Another kind of run than playing the game through.** It skips everything after the clock tower, Dracula too.
- **The ending is a little damaged.** Two stray letters, an "a" and a "b", stand in the picture up to the title, and one line of the cast, below "AND STARRING", is broken.
- **Two controllers.** The second one is used in the last two frames only. Opposite directions are never pressed at once.
- **Not polished.** Our searches were short, so a faster way is likely.
- **Only the American version.**
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## What was known before

**Buttons as a program: scrimpeh, 20 October 2024.** By scrimpeh's [post](https://tasvideos.org/Forum/Posts/532426), which we have read, rooms that do not exist damage the numbers by which the game picks its routines, until it jumps into its memory. There the processor reaches `$26` to `$29`, the same four bytes with the buttons of both controllers that we use. scrimpeh's buttons change the number of what the game is doing from 4 to 7, the hidden stage select. From there the recording goes to Dracula and completes the game in 1:12.83, in an emulator; Alyosha tried it on a console, where it failed. We do not know whether the 1:12.83 counts up to the last button, as we do, so we give no exact difference. For a direct jump to the credits the number would have to become `0C`. The post says that this may be possible too, but that the usual instructions do not fit, because every button that is newly pressed also counts as held, and that a try with what stood in the registers did not work out. Our way brings the `0C` along: the instruction just before the buttons leaves it in the register A. We found the post only after the first publication of this page ([history](../history.md#castlevania-iii)).

**Other jumps.** On 26 December 2026 we searched the public toolassisted.run archive, YouTube (through web search), GitHub, the Castlevania speedrunning wiki and the web in English, Japanese, Chinese and Spanish. We found no earlier jump straight to the ending, and no faster run from a new game without running memory as a program than the 14:05.691. The authors' [notes on it](https://tasvideos.org/10249S) mention no such jump. Of TASVideos we have read only those two pages; we could not read speedrun.com, tcrf.net, Reddit, GameFAQs or Bilibili.

**The stairs trick is not ours, and we do not know who found it.** The earliest description that we found is "Hidden Worlds Glitch" on [David Wonn's page](https://web.archive.org/web/20070421114923/http://davidwonn.kontek.net/nes.html) (copy of 2007), sent in by Flying Omelette, who did not claim to have found it. ThomasMLittle showed [the warp to stage A](https://www.youtube.com/watch?v=OgtZ62hqRZw) in a run in 2013. KarmaJolt showed in 2020 that [Trevor alone can leave the stairs](https://www.youtube.com/watch?v=pf05MNH9VSw) by climbing back and forth, the way that we use.

## How it was made

An emulator of our own, compared with BizHawk byte by byte, searched room by room. It pressed random buttons, remembered the fastest way to every place, and went on from there. The agents chose the route and said which exits not to take. For the way through stage 1 and the clock tower it played about 180 million frames. For the recording for both emulators a last search looked for buttons with which BizHawk and Mesen play the same game; it used Select, which does nothing here but moves the random number. The recordings count only because the emulators by others play them from power-on. The programs are in [search](search/README.md).

A project by jfulfo and Claude. jfulfo chose the direction, supplied their own copy of the game and made the decisions. Claude, an AI model by Anthropic working as several agents, found the way from the rooms behind the stairs to the ending, wrote the emulator and the searches, and made the recordings, the tests and this text. The project is independent: Anthropic, Konami, the makers of BizHawk and the authors of the earlier runs have nothing to do with it.
