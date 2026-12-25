# What was wrong on the way

## Pac-Man

All of this happened on 24 December 2026 and in the night after it.

- **First only with changed memory.** The error in the addition was first shown from a state set up by hand, and the notes said so. A search then found it in games from power-on, first the one that
  loses 10,000 points, minutes later the one that gains 9,800. Nothing was claimed before both had played back in MAME, with controls that leave out the last coins.
- **A second error is not claimed.** With changed memory one bonus life can be counted twice. No game from power-on was found that does this.
- **Then a whole game.** The gain was moved from a short game on level 5 to level 15, and from there to a complete game with more points than the "perfect" 3,333,360: 3,340,670 with one error, then 3,349,790 with three and 3,350,500 with four.
- **Then without coins during play.** Until the evening the text said that we had nothing above 3,333,360 without them. Then came a wrong addition on level 5 on one coin, which *lost* 200 points, and after it the gain on level 8 in a whole game that needed the step of the game's clock to ten hours: its coin had to wait 9.7 hours. That game is not in this repository, because better ones, with the coin after 12 seconds, came later the same evening: 3,335,360 points, and then 3,337,960.
- **From one wrong addition to five.** The first public version, on 24 December, had 3,337,960 points. The same night came games with two and three wrong additions, 3,341,460 and 3,345,460 points, which are not in this repository, and then the one with five, 3,350,560.
- **Coins belong in the headline.** The first texts said only in a later paragraph that coins are put in during play. The scores now stand in categories, and the headline says it.
- **"It does not eat everything" was too vague.** A first text said only this about the points that the long game gives up. The README now lists them.
- **Wait states.** The recordings rest on the timing of MAME, which has no wait states. The first text said only that a real board differs. The rule that we know from second-hand descriptions was then built into a copy of our emulator; the error exists
  there too, with other inputs. No board was measured.
- **Is it new?** We found no earlier report of this bug. Read on 24 December 2026: the bug page of the arcade game on tcrf.net (by a person, since it refuses programs; four entries, none about the score), the
  annotated Ms. Pac-Man disassembly in BleuLlama/GameDocs, the disassembly on cubeman.org, Don Hodges' articles (archive copies), an article on debigare.com, the first pages of a thread of 2008 on classicarcadegaming.com,
  and parts of an archived Wikipedia talk page. An article on perfectpacman.com, read later that day, lists unverified claims of 1982 and 1983 far above 3,333,360 and no score error. Not opened: the Fandom wiki. A second search that evening covered YouTube (21 searches), the web (31) and GitHub (9), with the same result. A search that finds nothing does not prove that nobody knows it.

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
