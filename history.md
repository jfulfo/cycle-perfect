# What was wrong on the way

## Pac-Man

All of this happened on 24 December 2026, before the first release.

- **First only with changed memory.** The error in the addition was first shown from a state set up by hand, and the notes said so. A search then found it in games from power-on, first the one that
  loses 10,000 points, minutes later the one that gains 9,800. Nothing was claimed before both had played back in MAME, with controls that leave out the last coins.
- **A second error is not claimed.** With changed memory one bonus life can be counted twice. No game from power-on was found that does this.
- **Then a whole game.** The gain was moved from a short game on level 5 to level 15, and from there to a complete game with more points than the "perfect" 3,333,360: 3,340,670 with one error, then 3,349,790 with three and 3,350,500 with four.
- **Then without coins during play.** Until the evening the text said that we had nothing above 3,333,360 without them. Then came a wrong addition on level 5 on one coin, which *lost* 200 points, and after it the gain on level 8 in a whole game that needed the step of the game's clock to ten hours: its coin had to wait 9.7 hours. That game is not in this repository, because better ones, with the coin after 12 seconds, came later the same evening: 3,335,360 points, and then 3,337,960.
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
