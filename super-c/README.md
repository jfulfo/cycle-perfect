# Super C (NES): the credits after 80 seconds, and a program of our own, typed with two controllers

![Four pictures. Level 1 with two players and a wall cannon; the same place, frozen, with broken figures, while the program is typed; a black screen with THIS TEXT IS NOT IN SUPER C, TYPED WITH TWO CONTROLLERS, NOW THE ENDING; the credits with the word STAFF](text.png)

**Tool-assisted: from power-on, two controllers alone make Super C (Konami, 1990, American version) run the buttons as a program.** A player dies at the worst possible moment, and the game loses its place. There are two recordings:

- **The credits:** from level 1 straight to the full credits. The last button is pressed in frame 4,799, after 1 minute and 19.85 seconds.
- **The text:** the buttons type a program of 254 bytes that is not in the game. It writes the three lines above on the screen and then starts the credits. The last button is pressed in frame 5,093, after 1 minute and 24.74 seconds.

**Status: TESTED**, in BizHawk 2.11.1. Both recordings show the credits from STAFF to the Konami logo there. In Mesen 2.1.1 the recording of the credits does not work from power-on ([Limits](#limits)).

The fastest tool-assisted runs that we know of play the game through: [11:18.716 with two players](https://www.youtube.com/watch?v=pRQUEDROPeU) by zyr2288 and aiqiyou (2021) and [11:50.397 with one player](https://www.youtube.com/watch?v=bSYJl13tDD4) by Xipo, feos and Koh1fds (2016). Ours jumps to the credits, so it is another kind of run and does not replace them.

## How it works

**1. A switch in two steps.** The cartridge holds more than the console can see at once, so the game keeps switching parts of it in and out. Each switch takes two steps: first the game says which window it means, then which part belongs there.

**2. An interruption between the two steps.** Sixty times a second the console interrupts the game to draw the next picture, even if the game has not finished its work. If it is late, the interruption chooses another window and, in the American version, does not always put the first choice back. The European version, Probotector II, does.

**3. A death at the worst moment.** In frame 4,793 a player dies, and the game plays the sound for it. That frame has so much work that the interruption comes exactly between the two steps of a switch that belongs to this sound. The part with the sounds stays in the place where the routines of the enemies should be. Next the game looks up what a wall cannon has to do, finds a piece of sound data instead of an address, and jumps to a place in its working memory that was never meant to be a program.

**4. The buttons become the program.** From there the processor runs through the memory in a circle, and in each round it passes the eight bytes where the game keeps the buttons of the two controllers: the four numbers in the table, twice. A byte is one number for eight buttons: Right 1, Left 2, Down 4, Up 8, Start 10, Select 20, B 40, A 80, in hexadecimal. The first two numbers are the buttons newly pressed on controller 1 and 2, the other two all that are held.

These are the last eight frames of buttons in the recording of the credits:

| frame | controller 1 | controller 2 | in the memory | what the processor makes of it |
|---:|---|---|---|---|
| 4,792 | Down Left Select B | Up Down Start B A | `46 1C 66 DC` | `LSR $1C` `ROR $DC`: the first halves the number that says "the last frame is not finished". After four rounds it is 0, so the next frame begins normally and the game reads the controllers again |
| 4,793 and 4,794 | Select A | Up Right Start B A | `80 01 A0 D9` | `NOP` `LDY #$D9`: nothing that matters, the circle goes on |
| 4,795 and 4,796 | Up Down Left Select B A | Up Right Select B A | `4E 20 EE E9` | `LSR $EE20` `SBC #$4E` **`JSR $E9EE`**: the call is what counts. It enters the game's own routine for a player who has beaten the game, and the credits are chosen |
| 4,797 and 4,798 | Down Left Right | Up Down Left Right Start B A | `01 16 07 DF` | `ORA ($16,X)` `SLO $DF`: nothing that matters |
| 4,799 | Up Left B | Up Left Right Select Start B A | `48 20 4A FB` | `PHA` **`JSR $FB4A`**: enters the end of the game's own start-up code, which leads to the place where the game waits for the next frame. The circle is over, and the credits run |

From frame 4,800 on nobody presses anything.

![Four pictures from the recording of the credits. Level 1; the same place with its graphics broken into wrong pieces; the credits with the word STAFF, while soldiers and shots of the level still stand on the screen; the Konami logo at the end of the credits](credits.png)

## Our own program

The recording with the text loses its place in the same frame, 4,793. Then it takes 299 frames more and builds something larger.

**1. It closes the circle.** Within 13 frames the buttons put three bytes into the memory right behind the button bytes: `4C F3 00`, which is `JMP $00F3`, "go back to the buttons". From now on the processor runs nothing but the two bytes of the buttons that are held, one small instruction in each frame.

**2. It types a loader,** 38 bytes, in the free memory at `$00A0`. Each byte takes four frames. This is the first one, 78:

| frame | controller 1 | controller 2 | in the memory | what the processor makes of it |
|---:|---|---|---|---|
| 4,808 | Select A | Up Start Select B | `A0 78` | `LDY #$78`: take the number 78 |
| 4,809 | Down A | Select A | `84 A0` | `STY $A0`: store it at the place A0 |
| 4,810 | A | Select A | `80 A0` | nothing |
| 4,811 | Down Select A | Up Start Select B | `A4 78` | nothing that matters |

**3. The loader takes the rest faster.** One changed number in `JMP $00F3` starts it, in frame 4,965. In each frame it lets the game read the controllers and stores what is held: two bytes a frame, 254 bytes in the frames 4,967 to 5,093.

**4. Our program runs.** It empties the screen, writes the three lines and waits about nine seconds. Then it calls the game's own routines: clean the work memory, start the sound, a player has beaten the game. So these credits have a clean picture.

The program and the words are ours. The shapes of the letters are the game's. [The whole program, with comments](own-program.txt)

## See it yourself

You need [BizHawk](https://github.com/TASEmulators/BizHawk/releases/tag/2.11.1) **2.11.1** and your own copy of Super C (USA). The game is not included. Without its 16-byte header the file has the SHA-1 `b630af147818fa61a1b45551f35c4fb4bc1357aa`. In this folder, on Windows in Git Bash with paths like `C:/...`:

```sh
export BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/super-c.nes
sh play.sh watch NEWFOLDER credits          # from power-on at normal speed: 80 seconds to the credits
sh play.sh watch NEWFOLDER text             # the same with our text, after 85 seconds
sh play.sh watch NEWFOLDER text 4600        # fast up to frame 4,600, then at normal speed
sh play.sh check NEWFOLDER text             # fast; ends with OK or FAILED and saves pictures; also: credits
sh play.sh check NEWFOLDER text-control     # a control, which must end with FAILED; also: credits-control
```

`NEWFOLDER` is a folder that does not exist yet. A check takes about a minute on our PC. It reads the memory of the game, prints the button bytes of the first table or the three lines on the screen, and compares the text of the credits at five moments. It never writes to the memory. You can also open the two movies, [credits.bk2](recordings/credits.bk2) and [text.bk2](recordings/text.bk2), in BizHawk by hand; they have empty frames at the end, so that the credits play out.

## What was checked

| check | result |
|---|---|
| both recordings in BizHawk, from power-on, by the agents that made them | the full credits; in the second one our text before them |
| the same by the coordinating agent, in its own copies of BizHawk, with pictures of all pages of the credits | the same |
| the same by the agent that wrote this page, with `play.sh check` | `OK` for both |
| the credits: every instruction from frame 4,790 to 4,802, written down while BizHawk played | the button bytes run as in the first table |
| the text: loader and program read from the memory while BizHawk played | every byte as in [own-program.txt](own-program.txt) |
| the credits after our text, beside those of the game's own way to its ending, which was started by hand in the memory for this: 24 moments | the same, but for the bobbing of the helicopter and text that is one step further |
| the recording of the credits in Mesen 2.1.1, from power-on, in 7 start phases | **it does not work**: no credits in any of them ([why](#limits)) |
| control of the credits: without Right on controller 2 in frame 4,795 | `FAILED`: the call goes to another place, and no credits come |
| control of the text: other buttons on controller 1 in frame 5,087 | `FAILED`: the last line is NOT THE ENDING. The text really comes from the controllers |

## Limits

- **Made for the timing of BizHawk.** In another emulator, Mesen 2.1.1, the recording of the credits does not work from power-on, in none of the 7 start phases that we tried; the best one follows BizHawk for 3,439 frames. The game reads the controllers twice and drops the buttons of a frame if the two readings differ, which happens when a sound sample is fetched at that moment. BizHawk and Mesen differ by about two processor cycles in one such fetch, and we do not know which of them is right. The glitch itself exists in Mesen too: started by hand from BizHawk's state shortly before the death, the credits ran for 186 of 1,098 timings. The recording of the text was not tried there.
- **No real console was tried, and the recordings may fail there.** During the first frames of the glitch the processor also reads the picture chip while it draws. With random answers to those reads, which is harsher than a real chip should be, our own emulator got the credits right in only 4 of 200 trials and the text in none of 200. Once the circle is closed, the text came in 200 of 200. Some of the instructions on the way are undocumented ones.
- **Two controllers, and the code for 10 lives** on the title screen.
- **Opposite directions at once,** such as Left and Right, are pressed in 49 frames of the first recording and in 197 of the second (91 on controller 1, 136 on controller 2). The game accepts them, but the cross of an ordinary controller does not allow them.
- **The picture of the 80-second recording is not clean.** Soldiers and shots of level 1 stay frozen on the screen during the credits. After our text they are gone.
- **The American version only.**
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## What was known before

- **Running controller input as code** is a known technique on the NES and other consoles, for example in [Metroid](https://github.com/RandyCabbages/nes-metroid-ace), whose credits were reached that way too, as its page says; what is ours is doing it in this game.
- **How the game is built.** The [commented disassembly by vermiceli](https://github.com/vermiceli/nes-super-c), of the American and the European version, helped us to find the bug.
- **Earlier jumps to the credits.** On 26 December 2026 we searched the web in English, Japanese, Chinese and Spanish, and also GitHub, and found no earlier jump to the credits or code execution in Super C, Super Contra (NES/Famicom) or Probotector II. We did not search TASVideos, speedrun.com, tcrf.net or Reddit directly. The closest result we found is the 2016 tool-assisted run by Xipo, feos and Koh1fds, which skips the final boss by a glitch.

## How it was made

An emulator of our own played level 1 again and again and looked for frames with so much work that the interruption falls between the two steps. A second program tried button bytes for the circle, and a third one turned our program into buttons. Everything counts only because BizHawk plays it from power-on.

A project by jfulfo and Claude. jfulfo chose the direction, supplied their own copy of the game and made the decisions. Claude, an AI model by Anthropic working as several agents, found the way, wrote the emulator and the searches, and made the recordings, the tests and this text. The project is independent: Anthropic, Konami and the makers of BizHawk have nothing to do with it.
