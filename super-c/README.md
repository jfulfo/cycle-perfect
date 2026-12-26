# Super C (NES): the credits after 80 seconds, and a program of our own, typed with two controllers

![Four pictures. Level 1 with two players and a wall cannon; the same place, frozen, with broken figures, while the program is typed; a black screen with THIS TEXT IS NOT IN SUPER C, TYPED WITH TWO CONTROLLERS, NOW THE ENDING; the credits with the word STAFF](text.png)

**Tool-assisted: from power-on, two controllers alone make Super C (Konami, 1990, American version) run the buttons as a program.** A player dies at the worst possible moment, and the game loses its place. There are two recordings:

- **The credits:** from level 1 straight to the full credits. The last button is pressed in frame 4,802, after 1 minute and 19.90 seconds.
- **The text:** the buttons type a program of 254 bytes that is not in the game. It writes the three lines above on the screen and then starts the credits. The last button is pressed in frame 5,113, after 1 minute and 25.08 seconds.

**Status: TESTED**, both from power-on, in BizHawk 2.11.1 and in Mesen 2.1.1 ([there in 2 of 7 start phases](#limits)). Both show the credits from STAFF to the Konami logo.

The fastest tool-assisted runs that we know of play the game through: [11:18.716 with two players](https://www.youtube.com/watch?v=pRQUEDROPeU) by zyr2288 and aiqiyou (2021) and [11:50.397 with one player](https://www.youtube.com/watch?v=bSYJl13tDD4) by Xipo, feos and Koh1fds (2016). Ours jumps to the credits, so it is another kind of run and does not replace them.

## How it works

**1. A switch in two steps.** The cartridge holds more than the console can see at once, so the game keeps switching parts of it in and out. Each switch takes two steps: first the game says which window it means, then which part belongs there.

**2. An interruption between the two steps.** Sixty times a second the console interrupts the game to draw the next picture, even if the game has not finished its work. If it is late, the interruption chooses another window and, in the American version, does not always put the first choice back. The European version, Probotector II, does.

**3. A death at the worst moment.** In frame 4,793 a player dies, and the game plays the sound for it. That frame has so much work that the interruption comes exactly between the two steps of a switch that belongs to this sound. The part with the sounds stays in the place where the routines of the enemies should be. Next the game looks up what a wall cannon has to do, finds a piece of sound data instead of an address, and jumps to a place in its working memory that was never meant to be a program.

**4. The buttons become the program.** From there the processor runs through the memory in a circle, and in each round it passes the eight bytes where the game keeps the buttons of the two controllers: the four numbers in the table, twice. A byte is one number for eight buttons: Right 1, Left 2, Down 4, Up 8, Start 10, Select 20, B 40, A 80, in hexadecimal. The first two numbers are the buttons newly pressed on controller 1 and 2, the other two all that are held.

These are the last ten frames of buttons in the recording of the credits:

| frame | controller 1 | controller 2 | in the memory | what the processor makes of it |
|---:|---|---|---|---|
| 4,793 | Down Left B | Up Down Right Start Select B A | `46 1C 46 FD` | `LSR $1C` `LSR $FD`: the first halves the number that says "the last frame is not finished". After four rounds it is 0, so the next frame begins normally and the game reads the controllers again |
| 4,794 and 4,795 | Up Down Left | Up Select B | `08 00 0E 68` | `PHP` `BRK` `PLA`: nothing that matters, the circle goes on |
| 4,796 | Up Left Right B | Up Left Right Start B | `41 13 4B 5B` | `EOR ($13,X)` `ALR #$5B`: nothing that matters |
| 4,797 and 4,798 | Up Down Left Right B | Up Down Left Right Start B A | `04 84 4F DF` | `SRE $04DF` `STY $4F`: nothing that matters |
| 4,799 | Up Left Right Start B A | Up Right Select B A | `90 20 DB E9` | `BCC` `DCP $90E9,Y` **`JSR $E9DB`**: the call is what counts. It enters the game's own routine for a player who has won. The routine clears the figures of the level away and chooses the credits |
| 4,800 | Down Select B | Up Left Right Start B A | `24 12 64 DB` | `BIT $12` `NOP`: nothing that matters |
| 4,801 and 4,802 | Up B | Up Left Right Start Select B A | `08 20 48 FB` | `PHP` **`JSR $FB48`**: enters the end of the game's own start-up code, which leads to the place where the game waits for the next frame. The circle is over, and the credits run |

From frame 4,803 on nobody presses anything.

![Four pictures from the recording of the credits. Level 1; the same place with its graphics broken into wrong pieces; the credits, with a helicopter in the evening sky and the word STAFF; the Konami logo at the end of the credits](credits.png)

## Our own program

The recording with the text is a game of its own. It loses its place in the same way and in the same frame, 4,793. Then it takes 320 frames more and builds something larger.

**1. It closes the circle.** Within 32 frames the buttons put three bytes into the memory right behind the button bytes: `4C F3 00`, which is `JMP $00F3`, "go back to the buttons". From now on the processor runs nothing but the two bytes of the buttons that are held, one small instruction in each frame.

**2. It types a loader,** 38 bytes, in the free memory at `$00A0`. Each byte takes four frames. This is the first one, 78:

| frame | controller 1 | controller 2 | in the memory | what the processor makes of it |
|---:|---|---|---|---|
| 4,828 | Select A | Up Start Select B | `A0 78` | `LDY #$78`: take the number 78 |
| 4,829 | Down A | Select A | `84 A0` | `STY $A0`: store it at the place A0 |
| 4,830 | A | Select A | `80 A0` | nothing |
| 4,831 | Down Select A | Up Start Select B | `A4 78` | nothing that matters |

**3. The loader takes the rest faster.** One changed number in `JMP $00F3` starts it, in frame 4,985. In each frame it lets the game read the controllers and stores what is held: two bytes a frame, 254 bytes in the frames 4,987 to 5,113.

**4. Our program runs.** It empties the screen, writes the three lines and waits about nine seconds. Then it calls the game's own routines: clean the work memory, start the sound, a player has beaten the game.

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
| the credits: every instruction from frame 4,792 to 4,806, written down while BizHawk played | the button bytes run as in the first table; no instruction in the working memory reads the picture chip |
| the credits beside those of the game's own way to its ending, which was started by hand in the memory for this: 24 moments | in BizHawk the same to the last pixel; in Mesen too, but for one moment in each start phase with about 300 other pixels at the helicopter |
| the text: loader and program read from the memory while BizHawk played | every byte as in [own-program.txt](own-program.txt) |
| the credits after our text, beside the same ones | the same, but for the bobbing of the helicopter and text that is one step further |
| both recordings in Mesen 2.1.1, from power-on, in 7 start phases | both work in the same 2 of them: the full credits, and in the second one our text before them. The working memory there, without the stack and one counter, was the same as in BizHawk in all 5,599 frames compared for the credits, and in all but 2 of 8,000 for the text. In the other 5 no credits |
| control of the credits: without Select on controller 2 in frame 4,799 | `FAILED`: the call is gone, and no credits come, in Mesen neither |
| control of the text: Left as well on controller 2 in frame 5,089 | `FAILED`: the first line ends with SUPER E in place of SUPER C. So the letters really come from the buttons |

## Limits

- **They depend on very exact timing.** The processor and the picture chip can start in different phases. In Mesen 2.1.1 we tried 7 of them, and the recordings work in 2.
- **No real console was tried, and the recordings may fail there.** Some of the instructions on the way are undocumented ones.
  - The credits: two kinds of these instructions, AHX and TAS, do not give the same result on every chip. BizHawk and Mesen use the usual one; with another one, in our own emulator, the credits did not come (the text did). The one empty address that is read on the way does no harm: with random answers there the credits came in 200 of 200 trials.
  - The text: during the first frames of the glitch the processor also reads the picture chip while it draws. With random answers to those reads, which is harsher than a real chip should be, our own emulator got the text in only 3 of 200 trials. Once the circle is closed, it came in 200 of 200.
- **Two controllers, and the code for 10 lives** on the title screen.
- **Opposite directions at once,** such as Left and Right, are pressed in 143 frames of the first recording (46 on controller 1, 117 on controller 2) and in 289 of the second (96 and 245). The game accepts them, but the cross of an ordinary controller does not allow them.
- **The American version only.**
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## What was known before

- **Running controller input as code** is a known technique on the NES and other consoles, for example in [Metroid](https://github.com/RandyCabbages/nes-metroid-ace), whose credits were reached that way too, as its page says; what is ours is doing it in this game.
- **How the game is built.** The [commented disassembly by vermiceli](https://github.com/vermiceli/nes-super-c), of the American and the European version, helped us to find the bug.
- **Earlier jumps to the credits.** On 26 December 2026 we searched the web in English, Japanese, Chinese and Spanish, and also GitHub, and found no earlier jump to the credits or code execution in Super C, Super Contra (NES/Famicom) or Probotector II. We did not search TASVideos, speedrun.com, tcrf.net or Reddit directly. The closest result we found is the 2016 tool-assisted run by Xipo, feos and Koh1fds, which skips the final boss by a glitch.

## How it was made

An emulator of our own played level 1 again and again and looked for frames with so much work that the interruption falls between the two steps. It played every game twice, with the timing of BizHawk and with that of Mesen, and went on only where both agreed. A second program tried button bytes for the circle, and a third one turned our program into buttons. Everything counts only because BizHawk and Mesen play it from power-on. The programs are in [search](search/README.md).

A project by jfulfo and Claude. jfulfo chose the direction, supplied their own copy of the game and made the decisions. Claude, an AI model by Anthropic working as several agents, found the way, wrote the emulator and the searches, and made the recordings, the tests and this text. The project is independent: Anthropic, Konami and the makers of BizHawk have nothing to do with it.
