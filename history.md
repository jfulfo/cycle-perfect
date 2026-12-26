# What was wrong on the way

## Pac-Man

All of this happened on 24 December 2026 and in the night after it.

- **First only with changed memory.** The error in the addition was first shown from a state set up by hand, and the notes said so. A search then found it in games from power-on, first the one that
  loses 10,000 points, minutes later the one that gains 9,800. Nothing was claimed before both had played back in MAME, with controls that leave out the last coins.
- **A second error is not claimed.** With changed memory one bonus life can be counted twice. No game from power-on was found that does this.
- **Then a whole game.** The gain was moved from a short game on level 5 to level 15, and from there to a complete game with more points than the "perfect" 3,333,360: 3,340,670 with one error, then 3,349,790 with three and 3,350,500 with four.
- **Then without coins during play.** Until the evening the text said that we had nothing above 3,333,360 without them. Then came a wrong addition on level 5 on one coin, which *lost* 200 points, and after it the gain on level 8 in a whole game that needed the step of the game's clock to ten hours: its coin had to wait 9.7 hours. That game is not in this repository, because better ones, with the coin after 12 seconds, came later the same evening: 3,335,360 points, and then 3,337,960.
- **From one wrong addition to nine.** The first public version, on 24 December, had 3,337,960 points. The same night came games with two and three wrong additions, 3,341,460 and 3,345,460 points, which are not in this repository. Then followed two with five, 3,350,560 and 3,355,660, one with seven, 3,368,860, and one with nine, 3,379,260. The ones with five and more were public versions and are all still here. The step from five to seven came from using a level twice.
- **Coins belong in the headline.** The first texts said only in a later paragraph that coins are put in during play. The scores now stand in categories, and the headline says it.
- **"It does not eat everything" was too vague.** A first text said only this about the points that the long game gives up. The README now lists them.
- **Wait states.** The recordings rest on the timing of MAME, which has no wait states. The first text said only that a real board differs. The rule that we know from second-hand descriptions was then built into a copy of our emulator; the error exists
  there too, with other inputs. No board was measured.
- **Is it new?** We found no earlier report of this bug. Read on 24 December 2026: the bug page of the arcade game on tcrf.net (by a person, since it refuses programs; four entries, none about the score), the
  annotated Ms. Pac-Man disassembly in BleuLlama/GameDocs, the disassembly on cubeman.org, Don Hodges' articles (archive copies), an article on debigare.com, the first pages of a thread of 2008 on classicarcadegaming.com,
  and parts of an archived Wikipedia talk page. An article on perfectpacman.com, read later that day, lists unverified claims of 1982 and 1983 far above 3,333,360 and no score error. Not opened: the Fandom wiki. A second search that evening covered YouTube (21 searches), the web (31) and GitHub (9), with the same result. A search that finds nothing does not prove that nobody knows it.
- **The paper fell behind.** Until 26 December it said that no route for a person was known, and that the games on one coin had not been tried with the waits of a real board. Both were out of date by then: the folders `pac-man-joystick` and `pac-man-board` have the answers. The waits were also still called "probable" in several places, after we had read them from the diagram.

## Pac-Man, a fast perfect game

Before this result was published, on 25 December 2026, except the last line.

- **The first search for earlier work missed two.** It did not find the tool-assisted video of levels 1 to 21 and PacmanPatternFinder. A second search did, and both are now on the page.
- **A control that changed nothing.** To see that the script notices a spoiled game, one joystick input was left out. The game stayed the same to the last dot. The control on the page leaves out 300 frames.
- **3:09:38 became 3:08:31.** Another game replaced the first public one the same day. It is 67 seconds faster, mostly because finished boards were improved further. The first one stays in the git history, in commit 0041ceb.

## Pac-Man, a level that a person could play

Before this result was published, on 25 December 2026.

- **"No person could" was too wide.** Our pages said that whether there is a pattern for a person is not known. The first routes found for it needed a coin during play, then two exact pushes, and one lost 200 points. The published one needs one exact push and no coin during play.
- **An early count was void.** The first "finds" of the search had no ghost on the energizer, so nothing could go wrong there. The search now checks this, and every find is played with a control.

## Pac-Man, in our model of the real board

Before this result was published, on 25 December 2026.

- **From hearsay to the diagram.** Until then we knew the rule for the waits only at second hand, and one thing in it was open: with which of two clocks the pattern begins. Midway's diagram settles it. Our best MAME game goes wrong on level 1 with these waits, so a new one had to be made.
- **The first bug in the model was a loss.** The first wrong addition on one coin came on level 7 and cost 200 points. The gain on level 9 came later the same day.
- **The first whole game was not safe.** It reached 3,337,860 points with five lives, but it let ghosts go through the tunnel while a level was played, and with some values of the byte that is read there it left its path. The published game does not.
- **The MiSTer core did not match.** Before we changed anything, we looked for a judge: Zilog's manual and the simulation of the chip's transistors both agree with our lengths of the three operations.
- **"The coin may come in three pictures" was too short.** This is true only if the joystick stays where it is, or begins with the play of each level. If the whole recording is moved by one picture, the game goes wrong on level 1. The text says it now.

## Castlevania

Before this result was published, on 26 December 2026.

- **A black screen first.** An earlier try reached the routine that loads the ending, but on the way it had switched off the interruption that draws the pictures. Nothing came for 5,000 frames, and it was not counted.
- **Two of our tests hid the way.** They gave up before the routine had finished loading, and so threw away every case that goes through it. The searches made with them do not count.
- **One of four failed in BizHawk.** Of the first four recordings that led to the ending in our emulator, one hung in BizHawk.

## Castlevania III

Before this result was published, on 26 December 2026, except the last three lines.

- **The first way was too slow.** The first recording from a new game to the ending needed 14:34.3, longer than the 14:05.691 by zggzdydp and scrimpeh, which plays on to Dracula. It needed a dagger that Grant throws, and a long wait for enemies to drop it; the candle needs neither.
- **297 endings that were none.** In our emulator the number of the ending stood in the memory, but the crash had also switched off the interruption that draws the pictures, so nothing more would come; the one that we played in BizHawk showed a frozen picture. None of them was counted.
- **A recording that we took back before publishing.** One in 9:26.28 played the whole ending in BizHawk. But it depended on what BizHawk answers for the empty lines of the controller port, and a console probably answers something else. Of the two recordings that are here now, the one for both emulators reaches the ending, in our emulator, with either answer. The faster one rests on the answers of BizHawk again, and its page says so.
- **The first public recording was 29.8 seconds slower, and it worked in BizHawk only.** Its last button was in frame 31,155 (8:38.40). It broke another candle, in another room, and in the last frame it needed all four directions at once on controller 2, which an ordinary controller does not give. In Mesen 2.1.1 it left the path early in all 7 start phases, because the random number runs differently there. The next one, 8:08.58, needed no such buttons and worked in both, in Mesen in 1 of the 7 phases.
- **Beating Grant was not necessary.** The 8:08.58 went through that fight and took Grant along. Trevor alone can leave the stairs before it, and both recordings that are here now go that way.
- **We were not the first to run the buttons as a program here.** The first public versions, on 26 December, said that we had found no earlier code execution in this game, and compared our time only with the 14:05.691. A final review on the same day found scrimpeh's post and recording of October 2024, which complete a new game that way in 1:12.83, about six minutes sooner than ours. The claim and the comparison are gone, and scrimpeh is credited.

## Super C

Before this result was published, on 26 December 2026, except the last line.

- **The first credits were only in our emulator.** In BizHawk the same recording froze. Our emulator lacked a signal of the console that says that too many figures stand in one line, and the run depended on it. It was added, and the search was run again.
- **The next recording showed the credits with a broken picture.** The buttons had chosen the credits, but the processor still ran in its circle through the memory. In the recordings here the last press ends the circle.
- **Our own text, then scrambled credits.** The first recording with our program showed the text, but the credits after it broke up: the program had left one of the game's notes about the picture chip empty. It was reported as clean before anybody had looked at all pages. Now the program calls the game's own routine for these settings, and all pages were compared with a normal ending.
- **Not in Mesen.** The first finished recording of the credits was then tried in Mesen 2.1.1, where it does not work from power-on. Starts by hand from BizHawk's state work there for some timings, and our first count of them was too high: 10 of 16 "credits" that we looked at again were black screens.
- **Hits that did not repeat.** About half of the first recordings with an interruption at the right moment failed in a replay from power-on, because the search had gone on from saved states of another game. Since then each one is played from power-on before it counts.
- **The first public recordings were made for BizHawk alone, the new ones work in Mesen too.** The game reads the controllers twice and drops the buttons if the two readings differ. That happens when a piece of a drum sample is fetched at the same moment, and BizHawk and Mesen differ by about two processor cycles in one such fetch. The first recording of the credits, with the last button in frame 4,799, counted on such dropped buttons; the first one of the text, with the last button in frame 5,093, was not tried in Mesen. The new ones are 3 and 20 frames longer. They were made with both timings side by side, and no button changes at a reading while a sample plays. The new credits have no frozen soldiers and shots on the screen any more; that was luck, not design. The first recordings stay in the git history, in commit c379f60.

## Contra

Before this result was published, on 26 December 2026.

- **The first landing froze.** The first recording whose buttons brought the processor into the list of the bullets stopped the game there. The bullets were a longer way into the ending, by a call of the game's own routine, and it needed one byte exactly at the moment of the landing; a last shot had written over it. The shorter program used now adds one to a number and goes back, and its five bytes are finished 548 frames before the landing.
- **A wrong reading of our own program.** The first description had six bytes and began with the number that the last shot leaves. The record of the instructions shows that the processor skips it: the program is the five bytes behind it.
- **"Not in Mesen", which was wrong.** The first test in Mesen found no ending in any of 7 start phases. The test had set the phase at the first interruption and not at the reset. Set at the reset, the same recording works in 1 of them.

## Tempest

Before this result was published, on 25 December 2026.

- **The first test had help.** The nine heights were first written into the memory by hand, to see whether the rest works. Only then came the search for a player who carves them. The published recordings contain controls only.
- **One level was not enough.** The search on level 32 always stopped at six of the nine heights. A calculation then showed why: at the speed of that level a spiker can never leave two of them. Since then the player also uses level 44.
- **Replays that went wrong.** Three of four replays in a window failed while somebody worked at the PC: MAME also listened to the keyboard. With all input devices switched off none failed. The scripts for watching, here and for the other games, have done this since.
- **Inputs one frame early.** After going back in a game, an early version of the search noted the inputs one frame too early, and its recordings could not be replayed. That was corrected before any recording here was made.

## Dragster

Before this result was published.

- **"Legal" was missing from short versions of the claim.** A false start crosses the line in less than 5.57 s. The statement always excluded it; the
  wording now says so everywhere, together with "NTSC" and "in the model".
- **Two gaps in the written rules** that we started from: Reset does not clear the engine speed, and the race ends when the clock overflows. Both were
  found by reading the program and closed. The answer did not change.
- **Tone about earlier work.** A first text called the statement of the 2022 Coq project false. What we can say is that our transcription of it fails in our
  model, because of false starts. The project now stands first under earlier work.

## Game Boy Tetris

Before this result was published. "Reviewer" is the agent whose only task was to attack the results; "cross-check" is the agent that compared them with established emulators.

- **Interrupts one M-cycle late, in both of our Game Boy models.** The simulator and the Lean model took the vertical-blank and picture interrupts one
  M-cycle later than published hardware tests measure. They were written separately and agreed with each other, so their agreement hid the
  error. The reviewer found it with gbmicrotest; the cross-check found it with Wilbert Pol's and Gambatte's tests. The first version of the theorem was
  true, but of a machine that is not a Game Boy in this respect. The rule was corrected in both, the tests were added, and the theorem was proved
  again. The movie did not change.
- **Two movies rejected.** The checker refused the first two movies from the simulator: they claimed that the line counter always shows 99 in its low
  digits, but after 9,999 lines it passes through 03 for a few instructions at every clear. The simulator had looked less often. The claim in the file was corrected.
- **"The movie runs in SameBoy" would have been wrong.** SameBoy as shipped loses the game at frame 759, because its boot program is a rewrite that
  hands over at another moment. With the documented start-up timing the loop closes there. Later, with a route of two resets for its own start, SameBoy as shipped played
  the game too: the lead-in and three laps.
- **Any start-up state.** The first theorem was about one start-up timing, whose exact picture position rests on thinly documented tests. The theorem for a whole set of
  start-up states replaced it as the main one. The first idea for it, idle frames in front of the movie, was wrong: they reach only a quarter of the divider values. The game's own
  reset solved it.
- **An old pass for new files.** Lake, Lean's build tool, did not know that the theorems read a ROM, a movie and tables. After a change of one of these files it showed the old result as a
  pass, in no time. The old theorem was still true, but about the old files. It came up in the controls with damaged files. Now the files are declared as inputs, and `check.sh`
  also compares their hashes and deletes old results first. The controls with damaged files were run again after that, and each time the hash of the
  file was compared to be sure that it really had changed.
- **Tolerance.** An early report said that the picture position may be off by -1 to +2 M-cycles. Positions from +3 on had not been tried; the limit is +6.
- **Sources for the start-up position.** An early text said that no test fixes the picture position exactly. Two published test sets do, but their hardware is
  recorded only by a label. The text now says so.

## Donkey Kong 22-6

Before this result was published. "Reviewer" is the agent whose only task was to attack the results; "cross-check" is the agent that compared them with established emulators.

- **The squares beside Kong can be destroyed.** The report had called them permanent. The reviewer showed that a hammer on the top floor smashes them, so the
  argument "eight rivets need 1,290 frames" covers only play in which they stand. The timed search was repeated without the squares: still at most
  seven rivets. That no hammer can get there was then checked over all states with a hammer, and is now part of the proof.
- **A Lean theorem that rested on a false assumption.** It said that 22-6 cannot be completed, *provided that* a statement about Jumpman's movement holds. That
  statement was too broad: it allowed any picture on the screen and forgot that the squares beside Kong kill. Almost certainly it holds for no real start of the screen, and then the
  theorem says nothing about the game. It was found when the assumption was tested exactly as written, before anything was claimed in public. A concrete run then refuted
  it: from a start that it allowed (an altered screen that does not occur in the game) the program completes the level. The result went back to "searched" until there was a theorem without this assumption. Since then an assumption is first
  tested by running it, and a deliberately wrong version must fail the same test.
- **The final theorem first said less than its description.** It said that the program does not reach the address where a level is declared completed, but not which mode of the game follows. It now also says that play ends only with the death of Jumpman.
- **A final check that could never have finished.** Some flights came to the same state several times, and the check followed every copy, up to about 10^115 frames for one flight. Now such a state is a row of its own.
- **A control that accepted everything.** The test with a changed ROM byte looked only at the parts about movement, so it accepted a change in the test of the rivet count. It now runs every part, and that change is refused.
- **We were not the first to say it.** An early report had found no earlier claim that the screen cannot be completed. £e_Nécroyeur had calculated it in 2016, and is now credited.
- **A number in Lean differed from the text.** For a while the Lean hypothesis said 1,216 where the text said 1,221. The Lean file was corrected.
- **The first seven-rivet movie did not play back unaided in MAME.** It was shown only in our emulator, from a level 22 set up by hand, and the text said so. The cause was the moment at which a memory
  transfer gives the processor back. With that corrected, a new run from power-on plays back in MAME without help.
- **2,560 frames for screen 22-1 included 146 frames of pauses.** The right number of play frames is 2,414.

## Donkey Kong, the first screen

Before this result was published.

- **A search that went on from an old state.** After stepping back, the first version of the final search could go on from a state that no longer belonged to its list of inputs. It reported a good run, but in the replay a barrel came at frame 15,974 and Jumpman died at 16,389. The error was corrected and that part made again. Since then the search compares its own replay with what it found.
- **The target moved.** At first we compared with the best human score, 1,272,800. Then we found the tool-assisted game of October 2026 with 2,010,900 points, and the run went on past that. The first public version, on 25 December, had 2,030,800 points after two hours; the same run was then carried on to 3,002,800.
- **The idea is not ours.** The first text named only a forum topic as its source. A later search showed Kosmic's videos and the public note on holding barrels back. Since then we claim only the demonstration. On 26 December the topic itself could be read: Jeffw had named the idea and the way there on 9 December 2013, and is now credited first.
- **The round, first in a model that was too simple.** The first round that closed, and its proof, were for a model in which the processor never waits for the video memory. In the model with these waits the same inputs soon lose a life, so everything was made again for it, from power-on.
- **One byte did not come back.** In the model with the waits, the first pass of the new round came back except for one byte, a left-over below the stack. The round is therefore counted from the end of the first pass, at frame 1,082,291, where all bytes agree.
- **A counter that was read wrongly.** An earlier note said that with other settings the first life is lost at frame 1,578. The program counts one "death" there in every play, also in the right one, because the game sets up the screen. The lives are really lost at frames 2,010 and 2,239. The same note took a reset moment for a wrong one that belongs to the right 1.9 %.

## Punch-Out!!

Before this result was published, except the lines with a date.

- **51 pictures became 32.** The new second fight against Don Flamenco ends 51 pictures earlier. After the last hit the game waits for a counter with a period of 16 pictures, and after Macho Man for a longer one, so only 32 arrive at the end.
- **32 became 336.** A description by p0008874 of another end of the second fight against Piston Honda led to a new version. That fight ends 775 pictures earlier, and 336 pictures are left at the end of the game. On the game's clocks the movie lost more by this: 28.8 seconds instead of 7.8 altogether.
- **336 became 368.** The first public version, on 25 December, reached the last knockdown at picture 63,249. New second and third knockdowns of Don Flamenco make it 63,217, and the clocks lose 27.3 seconds instead of 28.8.
- **368 became 416.** Later on 25 December, 63,217 became 63,169, again by other second and third knockdowns of Don Flamenco. The clocks lose 26.6 seconds.
- **Faster and slower.** The movie saves real time and loses time on the game's clocks. The published run puts the clocks first, so the text does not say that ours is the better run.

## Punch-Out!!, the fight against Tyson

Before this result was published. Earlier versions of the search gave the same answer, and they were wrong in three places. A second AI agent, whose task was to refute the result, found all three. They were corrected and the search was run again from nothing; the answer did not change.

- **A bug.** If one situation was reached in the same picture with two different damages, only one was kept. It could have hidden a faster fight.
- **A gap.** Hits after long waits were bounded only by the situations already known, not by all possible ones.
- **A second bug.** Tyson had to fall as soon as he had lost enough health. Before 1:30 on the clock that is not safe. The second agent's own program had this bug too, so its agreement did not count there.

[More about them and about the checks](punch-out-tyson/MISTAKES_AND_CHECKS.md).

## Barnstorming

Before this result was published. "Reviewer" is the agent whose only task was to attack the results; "cross-check" is the agent that compared them with established emulators.

- **The assumption about the fire button was too strong.** The first theorems about the machine code assumed that the whole register of the fire button holds still during a frame. The chip drives only
  one of its eight bits. On consoles where the other bits are noise the assumption was false, and the theorems said nothing about them. After a similar mistake with Donkey Kong, the assumption was run
  as a program next to the game, and this showed it. Now only the driven bit is assumed. Every theorem was proved again, and the bounds did not change.
- **A bound with a wrong shortcut.** One variant of the search for the earliest first score discarded states by a table that ignored later goose hits. It was
  corrected and run again; the answer stayed.
- **An error of the reviewer.** The reviewer first reported a counterexample to that bound. Its own search had left out that the plane sinks while it
  is slow. Replaying the counterexample on the emulator exposed this, and the bound stands.
- **What the gain is.** The new movies stop pressing buttons 38 frames earlier, but the game is finished only 1 or 2 frames sooner. The report now says that first.
- A draft of the notes had the two knock heights (13 and 22 pixels) the wrong way round. The searches used the right ones.

## Pole Position

Before this result was published, except the line with a date.

- **MAME's score was wrong.** The first totals came from MAME's screen. Then we saw that MAME 0.289 adds some decimal numbers wrongly and gives this game 100 to 430 points too many. Since then we count the correct sum. That tpaxia had found and corrected the fault before, we learned later.
- **Correct adding from a wrong start.** Some of our totals added correctly, but began with a score that MAME had already made 80 to 170 points too high by the start of the race. They were withdrawn. Only totals counted from the start of the game are used.
- **Driving wide does not help.** An early idea was that cars far to the side count as passed sooner. A closer reading of the program showed that this is not so on this road.
- **The target moved.** The first target was 67,310, by hand. Then a search found the tool-assisted game by Prog61 of 2019, which shows 67,500, and that became the target.
- **68,363.87 became 68,612.28.** On 25 December another game replaced the first public one. The car waits longer before the qualifying lap, which gives other traffic, and a longer search found a race with 144 cars passed and 37 seconds left instead of 143 and 36.

## NES Tetris

Before this result was published.

- **Five timing errors in our emulator**, found by comparing it with Mesen (reset length, power-on alignment, a race on the status register, cancelled
  interrupts, DMA alignment). All corrected.
- **The list of things that must come back was incomplete.** A trial run came back to the position in the game but not to the state of the machine. The
  list was then made again by a program that disturbs every byte.

- **A trial lap that did not close** is how those bytes were found. The next one, a quarter of the full length, came back except for the long counters, as predicted.
- **A prediction that failed by one byte.** Before the full lap ended, a program predicted all 4,452 bytes of the final state. The lap closed, but the prediction was wrong in one byte, the game's count of its
  main-loop turns. In 4 pictures the interrupt came one instruction before the waiting loop: the work was finished, and our program had counted them as unfinished. The corrected prediction was made after the fact
  and proves nothing. The theorem does not use it; it compares the states.
- **An interrupt rule that is probably wrong, and a second loop.** After a taken branch our model first let an interrupt in at once, as Mesen does. We had listed this as open and built the first theorem with Mesen's rule. The
  coordinator then ran the case in the transistor-level simulation of the 6502 at visual6502.org: there the interrupt waits for one more instruction. With that rule the first movie plays the whole lap but does not close. The first
  theorem stays true for the model it states. The last 44,000 pieces were searched again with the other rule, a new loop closed, and the theorem about it is now the main one.
- **A loop that was not one.** The same search reported two closings. The file of one of them, played again from power-on, crashes at picture 54,289,960. That movie was withdrawn. The other one was accepted because of the
  replays from power-on, not because of the search.
- **Not every console.** With the clock position one dot later the first movie also plays the whole lap, and the state does not come back. So the theorem is about one exact power-on state, and the
  short versions of the claim now say so.
- **The margin was smaller than reported.** The program that made the movie reported a smallest margin of 8 processor cycles, at the landings that it chose. A scan of every picture then found 5, in a part taken over from the
  first movie, which was planned under the other interrupt rule.
- **From one start to every start.** One movie does not close from all starts, so the first theorem names one. Later the author found that the starts fall together into 90 states after ten pictures, and that the menus can lead each of them into the movie's own state. That became the second theorem.
- **A replay that was stopped.** The check of the whole movie in NesHawk, in 925 pieces, was ended after 224: 221 joined and three were refused.
- **Not all 256 levels.** The texts said that the short movie and the test runs of 310,000 to 320,000 pictures go through all 256 levels. They begin on level 18 and end soon after the wrap, so 6 to 16 levels are missing, all of them low ones. This was seen and corrected just before publication. The whole long movie does play all 256.
- **A control that was no control.** The coordinator changed one button press in the full movie, and the lap closed all the same: the press was harmless, and the state was the same again after 3 pictures. The control was
  repeated with 119 changes, of which 117 break the lap.
