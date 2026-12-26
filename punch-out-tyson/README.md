# Mike Tyson's Punch-Out!!: no Tyson fight faster than 1:58.61 found in a full search of our model

**No faster fight found in a full search of our model: none ends before 1:58.61 (clock frame 2,383), and 1:58.61 can be reached.** All of this was done in emulators and in programs made from the game's code, not on a real console.

**Status: SEARCHED, not proved.** This is no record: tool-assisted fights reached the same time long before us.

## What is counted
- **Cartridge:** the American *Mike Tyson's Punch-Out!!* (NES, revision PRG1), SHA-1 without the 16-byte header `b6f6bd9d78cdd264a117d4b647aee3309993e9a9`. No other version was searched.
- **Start:** the bell of round 1 is clock frame 0.
- **End:** the picture in which Tyson's health reaches 0 for the third time.
- **Time:** the game's clock, not real time. One clock frame is 1273/256 hundredths of a second. At 2,383 the counter in the memory stands at 1:58.50 (118.498 seconds). The game can draw only a few endings and shows this one as 1:58.61. The next better one, 1:58.48, needs clock frame 2,382 or earlier.

## Compared with published times

| Fight | Time | Remark |
|---|---|---|
| Our search | none before 1:58.61 | clock frame 2,383 |
| Tool-assisted, [McHazard, 2020](https://tasvideos.org/4226M) | 1:58.61 | ends at 2,383 when we play it |
| Tool-assisted, [Phil, 2004](https://tasvideos.org/59M) | 1:58.61, as given by Summoning Salt | not played by us |
| Human, Summoning Salt, [reported in February 2025](https://gonintendo.com/contents/45342-new-punch-out-world-record-achieved-with-a-sub-2-minute-tyson-tko) | 1:59.97 | the best as far as we know |

The search assumes perfect luck and perfect buttons; it says nothing about what a person can do. The European version has other timing; a [tool-assisted fight listed at 1:58.00](https://tasvideos.org/6563M) exists for it.

**Earlier work.** Summoning Salt has called 1:58.61 the theoretical limit. Bears Gaming Den calls the fight "proven tight" in a [video of 8 November 2026](https://www.youtube.com/watch?v=3zjOkjKt1ss), with a bound calculated from the opponent's schedule. We add a search of the whole fight that can be run again.

## How
Our model runs the game's own code, with more freedom than the game gives. A program followed every button choice and every random outcome up to the third knockdown. Situations that our rules treat as equal were counted once: 75,057,105 in all. A branch was dropped only when a lower bound showed that it ends after 2,382.

**A fight in the model may do what a real one may not:**
- press any buttons in any picture, also opposite directions;
- have every random decision come out as wished, where it has a chance at all;
- have Tyson change his guard whenever he stands idle, get up with the least health possible and never win any back;
- have Mac fall at any hit that hurts him, and go on after a count from any state that some count can end in.

So the limit holds for the game **if** the model leaves nothing out. In 23,006 fights in a full emulator (56.6 million pictures) we found nothing that the model does not allow.

## What it does not cover
1. **The model and our rules for equal situations** are tested, not proved.
2. **Two starts were searched,** both reached by password; in one of them, cells left over from before the bell were changed. Other starts were tested only in part.
3. **Buttons.** The search plays 21 button settings that stand for all 2,592. The set of all situations came out the same with all 2,592; most lists of next hits were checked with the 21 only.
4. **64-bit check numbers.** Two situations with the same number would go unnoticed. For the 75 million the chance is about 1 in 6,500, if the numbers behave like random ones.

The search presses nothing in the first pictures after the bell. That is no gap: we tested all 2,592 button settings, and in the first 38 pictures none changes anything. Nothing there is left to chance.

A second program, written by another AI agent, repeated the parts of the search. It found no missing hit and no missing situation, apart from 192 states after a knockdown of Mac. In a further test of 12 million states, played with exact values, the game never got to those ([details](MISTAKES_AND_CHECKS.md#counts-after-a-fall)). It used our rules and our kind of check numbers. A mistake in either could be in both.

Earlier versions of the search had two bugs and a gap; they are described [here](MISTAKES_AND_CHECKS.md), with all checks and their numbers.

**What would refute it:** a fight on this cartridge that ends at clock frame 2,382 or earlier.

[How results are checked](../STATEMENTS.md#how-results-are-checked)

## Repeat it
You need Linux, g++, Python 3 with NumPy, and your own copy of the game at `../roms/punchout.nes`. The search takes about an hour and a half on our PC with 4 threads, 4.5 GB of memory and 2 GB of disk.

    mkdir -p local; sh tools/repeat.sh local/run 2382 14 > local/run.log 2>&1

It should print `NO END BY FRAME 2382`. We ran this in an empty folder, and it did. A short check with the second program, about 15 minutes:

    sh tools/export.sh local/run; sh tools/check.sh 4 quick

The folders `build/` and `local/` then hold parts of the game. Do not pass them on.

The further tests, the attempts to refute the result and the search on a graphics card are in [search](search/README.md).

Search, programs and text were made by AI agents (Claude).
