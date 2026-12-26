# The Tyson search: mistakes in earlier versions, and what was checked

Belongs to [the page about the Tyson fight](README.md). Everything here was done by AI agents.

## Mistakes in earlier versions
Earlier versions of this search gave the same answer, and they were wrong in three places:
- **A bug:** if one situation was reached in the same picture with two different damages, only one was kept. It could have hidden a faster fight.
- **A gap:** hits after long waits were bounded only by the situations already known, not by all possible ones.
- **A second bug:** Tyson had to fall as soon as he had lost enough health. Before 1:30 on the clock that is not safe, because he acts differently from 1:30 on.

All three were found by a second AI agent, whose task was to refute the result. Its own checking program had the second bug as well, so its agreement did not count on that point. All three were corrected and the search was run again from nothing. The answer did not change.

## The search, twice from nothing
| Start | Situations | Situations after a hit | Result |
|---|---|---|---|
| password bell, cells left over from before the bell changed | 75,057,105 | 35,252 | no end by 2,382 |
| plain password bell, with the published files only | 75,057,105 | 35,252 | no end by 2,382 |

In the folder `results`, the logs `p4*.log` belong to the first run and `run*.log` to the second.

- The two agree state by state, except for one cell (`$3D`) that was set to an impossible value in the first. All lists that both made agree as well.
- Asked for an end by 2,383, the search finds one. The three knockdowns are then at clock frames 1,045, 1,682 and 2,383, as in the published fight.
- Checksums of the second run: `results/run.sums`.

## The second program
Another AI agent, which had not worked on the search, wrote its own emulator and its own model from our written rules (`rules/`). It checked the first of the two runs:

| What | Result |
|---|---|
| All situations, with our 21 button settings | the same 75,057,105, none outside our set |
| The same with all 2,592 settings | the same 75,057,105, and the same 35,252 after a hit |
| Ordinary lists of next hits, 21 settings | 6,555 of 6,555, 65,099 entries, nothing missing |
| Lists with every arrival (before 1:30), all 2,592 settings | 27 of 27, 1,502 entries, nothing missing |
| Lists across 1:30, all 2,592 settings | 10 of 10, 1,928 entries, nothing missing |
| Ordinary lists, made from another member of the class | 1,506 lists, 17,720 entries, nothing missing |
| Lists with every arrival, from all other members of their classes | 126 lists, 8,948 entries, nothing missing |
| Lists across 1:30, from all other members of their classes | 102 lists, 10,248 entries, nothing missing |
| Classes: do all members have the same next 30 pictures? | 3,618 classes with 28,834 other members, no difference |
| Last step, its own search over **our** lists | no end by 2,382; the earliest is at 2,383 |

On the second run (plain password bell) it made a shorter check: the whole set of situations, all counts, 61 lists, 100 classes and the last step, with 21 settings and the same outcome.

As a control, one entry was taken out of each list, together with all its later arrivals, and 99 of these lists were checked. All 99 were noticed.

**Ordinary lists are compared by pairs of damage and class, not entry by entry.** For each pair the earliest arrival must be the same. That is enough, because the search uses nothing else of these lists. They serve only for lower bounds and for the time after 1:30, where nothing depends on the clock and an earlier arrival at the same situation is never worse. And all members of a class have the same future. Lists before and across 1:30 are compared arrival by arrival.

### Counts after a fall
Here the two programs did not agree at first sight. The second one played every count from every state in which somebody falls:

| | Our results | Reached by both | Only ours | Only the second program |
|---|---|---|---|---|
| Tyson fell | 384 | 192 | 192 | 0 |
| Mac fell | 288 | 192 | 96 | 192 |

- **Only ours (288):** extra states. They do no harm: more possible situations can only make a lower limit lower.
- **Only the second program (192):** each of them equals one of our results in every compared cell but one. The countdown that runs while Mac is stunned (cell `$4A`) is still running when the count ends; in ours it is 0. That comes from a simplification: in the set of all situations this countdown may last as long as wished. The second program then played it with its exact value, from every stored state after a hit in which it runs: 12,028,024 states, and Mac never falls in any of them. So the exact game did not get to any of these 192. That is a test with our merged states, not a proof. `tools/check.sh` shows them as `HOLES 64` and `HOLES 128`.

It used our rules and our kind of check numbers. A mistake in either could be in both.

## The model against a full emulator
- **Second program** ([its fights and controls](search/second)): 23,006 fights, 56,570,832 pictures. 33,715,190 of them were looked up in our set, and none was missing. 305,102 hits were looked up in the lists, none was missing. No fight was faster than its lower bound.
- **Our own test:** 716 fights, 741,740 pictures (682,703 of them in counts). Every step was one that the model allows.
- **The agent that tried to refute the search:** 5,510,459 pictures. Every step was one that the model allows ([its programs](search/refute)).
- **The emulator itself:** ours has the same code as the one used for [our whole-game run](../punch-out/README.md). That one agreed with BizHawk 2.11.1 in all 14 last knockdowns and clock times of the whole game, the Tyson fight included.

These are samples. They show no gap; they do not prove that there is none.

## The first pictures after the bell
The search starts at clock frame 3, without buttons before that. We played every one of the 2,592 button settings in each picture from the bell on, and looked for random decisions (`tools/first3.cpp`). Up to picture 38 there is only one possible memory, apart from the buttons themselves, the random numbers, the stack and the sprites. No random decision is made. At picture 39 there are 18. Both starts gave the same.

## A search on a graphics card
A fourth agent searched the fight on a graphics card, with its own rules for what counts as equal. It found knockdowns at 1,045, 1,682 and 2,383 and nothing earlier. It had to drop many situations on the way, so this is evidence and no full search. [The programs](search/card).
