# NES Mike Tyson's Punch-Out!!: the whole game 416 pictures (6.9 seconds) faster in real time, 26.6 seconds slower on its clocks

**Status: TESTED.** This movie of button presses reaches the last knockdown of Mike Tyson at picture 63,169 after power-on. The published tool-assisted run that it is built on reaches it at picture 63,585.
That is 416 pictures earlier, 6.9 seconds of real time. **On the game's own clocks it is worse:** the times of the 14 fights add up to 26.6 seconds more. Earlier versions of this page had movies that reach it at pictures 63,249 and 63,217.

**This is mostly the work of McHazard.** The movie is built on [NES Mike Tyson's Punch Out!! (USA)](https://tasvideos.org/4226M) by McHazard, published at TASVideos on 5 July 2020 ([submission 6741S](https://tasvideos.org/6741S)),
under [CC BY 2.0](https://creativecommons.org/licenses/by/2.0/). **We changed it:** the ends of two fights are new, and the buttons after them were adapted. McHazard and TASVideos have not endorsed the change.

**The larger gain follows an idea of p0008874**, described on the page of an [unfinished movie of 2022](https://tasvideos.org/UserFiles/Info/637857034682592864): another end of the second fight against Piston Honda. We used the description only, not that movie.

## What this is not

- **The two runs have different aims.** McHazard writes that the published run "aims for in-game time, then real time". Ours gives up 26.6 seconds on the game's clocks for 6.9 seconds of real time. By McHazard's first aim, the published run is the better one.
- **It is not shown that nothing faster exists**, by either way of counting. There is no lower bound for the whole game, and a faster run probably can be made (see [Earlier work](#earlier-work)). For the fight against Mike Tyson alone, a full search of our model found none that ends before 1:58.61 (1:58.50 in the memory), the time that this fight has here: [the search](../punch-out-tyson/README.md).
- **It is about one cartridge**, the American *Mike Tyson's Punch-Out!!*, revision PRG1. The European version with Mr. Dream has published tool-assisted fights that are faster, for example [the run by yellowdice](https://tasvideos.org/6563M), whose last fight is listed at 1:58.00.
- **No real console was tried** with our movie. The published run is marked as verified on a console; this says nothing about our changes.
- [How results are checked](../STATEMENTS.md#how-results-are-checked)

## Whose work is which part

| pictures | part | by |
|---|---|---|
| 1 to 30,600 | from power-on into the second fight against Piston Honda | McHazard, not changed. The memory of the console is equal up to picture 30,600 |
| 30,601 to the end of that fight | the rest of the fight | new, found by [our search programs](search/README.md) after the idea of p0008874 |
| after it | Soda Popinski, Bald Bull II, Don Flamenco II up to its first knockdown | McHazard's fights hit for hit. We changed buttons so that the game's random numbers, which had moved, give the same luck again |
| from there to the end of that fight | the rest of the second fight against Don Flamenco | new, found by [our search programs](search/README.md) |
| after it | Mr. Sandman, Super Macho Man, Mike Tyson | McHazard's fights hit for hit, adapted in the same way |

## Where the time comes from

**Piston Honda II, 775 pictures.** From one minute on the clock this opponent has a rush in which, for five pictures, any punch to the body ends the fight at once, whatever health is left. The published run ends the fight earlier on the clock, with a third knockdown. Ours waits for the rush: the clock shows 1:00.99 instead of 0:39.97, but two counts fall away. The man who stays down is then counted longer, so of the 775 pictures 304 are left when the fight is over.

**Don Flamenco II, 109 more.** The opponent gets up from the first knockdown with 72 health instead of 64. This makes the count shorter. For the second knockdown Mac throws a star punch as soon as Don Flamenco is up, then two normal hits, which bring a star each, and two more star punches. For the third, two hits bring two stars, one more hit follows, and the last punch is a star punch into Don Flamenco's own hook, while the guard is down. The clock shows 1:03.61 instead of 0:58.00.

Not all of that arrives at the end, because the game waits for counters that come round at fixed intervals between the fights.

The game has two kinds of clock time. It counts in its memory, and it draws a final time on the screen that ends only in .00, .25, .48, .61, .82, .97 or .99. **The times above are drawn ones.** The table has both.

| fight | drawn on the screen, published | ours | counter in the memory, published | ours | last knockdown at picture, published | ours | difference |
|---|---|---|---|---|---:|---:|---:|
| 1 to 7 | | the same | | the same | 26,906 (fight 7) | 26,906 | 0 |
| 8, Piston Honda II | 0:39.97 | **1:00.99** | 0:39.88 | **1:01.01** | 32,630 | 31,855 | -775 |
| 9, Soda Popinski | 0:43.48 | 0:43.48 | 0:43.39 | 0:43.39 | 36,170 | 35,866 | -304 |
| 10, Bald Bull II | 1:08.48 | 1:08.48 | 1:08.37 | 1:08.37 | 40,799 | 40,495 | -304 |
| 11, Don Flamenco II | 0:58.00 | **1:03.61** * | 0:58.14 | **1:03.63** | 45,367 | 44,954 | -413 |
| 12, Mr. Sandman | 2:16.48 | 2:16.48 | 2:16.47 | 2:16.47 | 52,490 | 52,074 | -416 |
| 13, Super Macho Man | 0:43.25 | 0:43.25 | 0:43.22 | 0:43.22 | 57,316 | 56,900 | -416 |
| 14, Mike Tyson | 1:58.61 * | 1:58.61 * | 1:58.50 | 1:58.50 | 63,585 | 63,169 | -416 |

\* Worked out from the counter in the memory with the table of endings in the program, and not read from the screen: after the last fight no such time was drawn in our replay, and the second fight against Don Flamenco was changed after the drawn times had been read. The other drawn times were read from the picture memory in our own emulator, for both movies; in our movie the counters of those fights have not changed since.

The list of buttons itself is 63,169 pictures long, against 63,575 in the published movie. The published run's last inputs come before its last knockdown.

## Earlier work

- Bears Gaming Den said in a [video of 8 November 2026](https://www.youtube.com/watch?v=3zjOkjKt1ss) that 12 of the 14 fights of McHazard's run, the one against Tyson included, cannot be improved on the clock; the fights against King Hippo and Mr. Sandman were still being searched. That is about clock time. We found no published code or data for it.
- p0008874 uploaded an [unfinished movie](https://tasvideos.org/UserFiles/Info/637857034682592864) in 2022 with the other end of the second fight against Piston Honda. The page says that this saves real time but no clock time, and that the movie does not play to the end. We did not play it. Our end of that fight follows this idea.
- By extracts in search results, a strategy page of TASVideos lists an end of that fight with one punch, at 1:00.99 at best, the time that it has here. We could not read the page itself.

## Playing it

File: [movies/punch-out-real-time.bk2](movies/punch-out-real-time.bk2), for BizHawk with the core NesHawk. It needs your own dump of the USA cartridge, revision PRG1; the SHA-1 of the file without its 16-byte header is `b6f6bd9d78cdd264a117d4b647aee3309993e9a9`. Let the emulator
run on after the last input: the last knockdown is counted at that moment.

## What was tested

- One agent made the movie with our own emulator of the console and played it in BizHawk 2.11.1 from power-on. All 14 last knockdowns fall on the same picture in both. The coordinating agent played it in BizHawk 2.11.1 too and read the memory with its own script: the same 14 knockdowns and the same clocks.
- A second agent played the file in this folder, with its author line, in BizHawk 2.11.1 from power-on, and read the memory after each of 64,100 pictures with its own script. All 14 last knockdowns and their clock times are the same as in the table.
- Opposite directions are pressed together in 8 pictures. All 8 are McHazard's.
