# Which memory cells the search leaves out, and when

For someone who checks these claims from nothing, with the game file and without the headers of the search. US cartridge, fight against Tyson, round 1, clock frames 0 to 2,382 only.
Cells and code places are hexadecimal; places from $8000 to $9FFF have their bank (7 or 11) in front.
Mac's act = $50 without its top bit, Tyson's act = $90 without its top bit; top bit set = the act was chosen, its first picture is still to come. "Clock runs" = $301 is 0.

A rule says: *in this situation the value of these cells changes nothing that happens later*: no damage, fall, act, place in a script, or random choice, until the cell is written again.
The rules were tested, not proved. "Reads" are real reads before the cell is written again, in 5 runs; for reads by the empty cycles of a store instruction see the end.
"Wrong version" = the rule applied where it should not hold, or its cells erased at another moment, and how many differences or reads that gave. **"none fails" means: no test of ours could notice an error in this rule. Look there first.**

## 1. While the clock runs, nobody down

| No. | Left out | Situation | Reads after it | Wrong version |
|---|---|---|---|---|
| 1 | 15 52 53 56 59 5B 7D-7F | $50 = 01 exactly, $51 < 80, $53 >= 7 (he stands and breathes) | 52 at 11:$8321, 53 at 11:$8327, 15 at 11:$8385: which breathing picture. **15 must be a real value (the search uses B0; it is left out in every act), never 00.** 59 is read at 7:$84AA when Mac's next act is chosen; safe only because it is always 0 there | turned round: 52 read 676 times, 5B at 11:$851A 123 times |
| 2 | 92 93 96 9B 9D-9F | Tyson stands (act 1, his standing script), $9A = 0. Only if his guard may change in any picture | 92 at $C4FC, 93 at $C552: bobbing | turned round: 92 read 751 times, 93 725 times |
| 3 | 70 71 B0 B1 | always (places on the screen) | B0 B1 at $C841 (added to) | none fails |
| 4 | 56 | Mac's act not 3-8, D, E and below 40 | none | turned round: read at 11:$8558 597 times |
| 5 | 5B | Mac dodges (3-8, E), acts 1, 2, 10 and above, or a new act is chosen | none | turned round: read at 11:$851A 60 times |
| 6 | 6A | $50 is not 07 exactly (duck). 87, a duck just chosen, counts as "not 07" | none | turned round: read at 11:$8419 594 times |
| 7 | 9B | $9A = 0 | none | turned round: read at $C546 603 times |
| 8 | 3B0 3B1 | always | **3B0 at $B3B7: compared with 0E; equal would start a combination of punches.** 3B1 at $B2CC (Mac falls: compared with a table value) and 7:$838B (counted up) | erased cells give no difference. 3B0 = 0E is an alarm in the search: it never occurred in the whole closed set |
| 9 | 92-96 9A | Tyson has chosen a new act ($90 >= 80) | none | turned round: 92 read 775 times |
| 10 | 9D-9F | new act chosen, or his script place $94/$95 is below $9650 (not in a subroutine) | none | turned round: read at $C6AC-$C6B4 782 times |
| 11 | BD | always | none | **none fails** (read only by later-round patterns, READ) |
| 12 | 7D-7F | new act of Mac, or $55 < 9E (not in a subroutine) | none | **none fails**: the other case never occurred (0 of 35,252 hit states, 0 of 18,204 sampled states) |
| 13 | 52-55 | Mac has chosen a new act ($50 >= 80) | none | turned round: read at 11:$8321-$8329 693 times |
| 14 | 4FE, top bit of 4FF | $90 is not 01 exactly, and $AC < 80. 81, act 1 just chosen, counts as "not 01" | 4FF at $C289 | turned round: 4FE read at $C2AB 557 times |
| 15 | C0-C4 3C3 3C4 | always outside counts | none | erased during a count: 105,331 differences (these include the cells themselves) |
| 16 | 39E | always outside counts | none | erased at the fall: 55 differences, during a count: 216 |
| 17 | 328 329 32A | $BC is not 0 (Mac is not tired) | none | turned round: read at 7:$84BD, $84F6 425 times, $84E2 189 times |
| 18 | 8F | always (number of Mac's falls; erased, he may fall more often: allows more) | 8F at $B2A5 (counted up, compared with 3) | none fails; the third fall is left out by $3C1 instead |
| 19 | C5-CA | always outside counts | none | erased during a count: 240 differences |
| 20 | 3D2 | always (kind of the last hit) | 7:$8512, the only reader in the program, inside the damage routine | none fails; but READ: each of the 7 calls of 7:$8503 and 7:$84FF writes 3D2 first, in the same picture |
| 21 | 3C1 5D2 | always; at every fall of Mac both values 0 and C are tried | 3C1 at $B2C0 | erased at the fall: 143 differences |
| 22 | 4D0-4D3 | Tyson's act is not 41 | none | erased during a count: 381 differences |
| 23 | 344 | $343 = 0 | none | not noticed in 6,000 pictures against the real game: **none fails** |
| 24 | 3C9 3CA | always; at every fall of Tyson both values are tried | 3CA at $B2FE, 3C9 at $B31E | erased at the fall: 0 differences: **none fails** |
| 25 | 35 37 39-3C | low half of $36 not 0 and $36 < 80, also while the clock stands (he will take a new script first) | none | turned round: 37 read 613 times, 39 612, 3A-3C 529 |

## 2. In the picture in which someone falls, before the count

| No. | Left out | Situation | Reads after it | Wrong version |
|---|---|---|---|---|
| F1 | D0-DF E0-F0; 15 if $50 >= 80 | always (buttons, scratch, sound). 15 gets the real value B0, never 00 | several, buttons and scratch | erased D0 D2 D3 during a count: 0 differences: **none fails** |
| F2 | 52-59 5B 6A 7D-7F | $50 >= 80 | none | turned round: read 5 times of 6 cases; erased 52 53 in a count: 105,107 |
| F3 | 92-9B 9D-9F | $90 >= 80 | 97 at $C319, but only if 99 is not 0; the search has 99 = 0 (F6) | turned round: 92 read 85 times of 91 |
| F4 | 61 63 64 66 67 | $60 = 0 (no sprite effect runs) | none | turned round: 63 64 66 67 read, 11 of 11 |
| F5 | 74-77 (the punch that landed) | always | none | lost at every picture of the fight: 75: 27,079 differences, 74: 611. At the fall: 0. A sample of 700 falls, all buttons and luck, gave the same 433 states with and without the rule |
| F6 | B4 99 | always | 99 at $C2F7. The search has 0; a real 1 occurred at 2 of 1,758 falls (found by the independent checker, no difference in outcome) | lost in the fight: B4 124 differences, 99 310. In a count: 0 |
| F7 | 321 322 | always (hearts are free in the search) | none | 0 differences: **none fails** |
| F8 | 3C9 3CA | Tyson down: set to 8 and 1 | 3CA at $B2FE | 0 differences: **none fails** |
| F9 | 39 3A | always | none | 0 differences; a later rule (25) erases them again |
| F10 | 4A | not 0: set to FF once, in the picture of the fall, then counted down as in the game; it may also run out in any earlier picture of the count | - | 0 differences: **none fails** |

Carried past a count unchanged (taken out before it, put back after it): 39 3A; 4FF; 328 32A; C5-CA (only if Mac is down); 8F; 6B. Not put back: 4FF 99 differences, 6B 99 differences; for the others **none fails**, because a rule of part 1 erases them again.

## 3. Cells that are never compared

Everything that is not in this list is taken from one fixed picture of the start of the fight:
00 05 30-32 36-3D 4A-4D 50-56 58-5B 68 6A 6B 70 71 74-77 7D-7F 8E-9B 9D-9F AB AC AF-B1 B4-BD C0-CA CF 300 301 320-324 328-32A 340-344 347 348 390 391 397 398 39E 3B0 3B1 3C0-3C5 3C9-3CB 3D2 3E5 4D0-4D3 4FD-4FF 500-50D 520-52D 560-56D 580-58F 5AF 5B8-5BC 5C5 5D2.
Not compared although the fight reads them: 18 1E (random numbers, picture counter: free or drawing), 60 (sprite effect), 410 (drawing).

## 4. Values that are free in the search on purpose (it allows more than the game)

Health of both (Mac: each hit is tried with 60 and with the last point; Tyson: he may fall or stay up once the damage is enough), hearts, all random choices, the picture in which Tyson's guard changes, the picture in which the countdown 4A runs out, the picture of 1:30.

## Mac's health

Read at 7:$8507 (damage), 7:$8530 and 7:$8535 (4 won back), $B338 (Tyson falls: is it exactly 60?), $B43F (kept over a count, $397, back at 11:$84BE) and for the bar (7:$8825-$8838). Every value from 1 to 60, every button and all luck, on 18,000 states: no outcome that the search does not try (`tools/machealth.cpp`; two controls fail).

## How the numbers were made

`tools/sidebyside.cpp`: all 2,048 cells beside the shortened state, compared after every picture, 9.6 million pictures with 8,044 falls of Mac and 2,441 of Tyson: 0 differences. From 16,000 states of the closed set, with the left-out cells filled from other real pictures: 0 differences. Both run on the relaxed model of the game, not on the game itself.
Store instructions with an index read their target once without using it ($AEFD, 7:$85D6, $B2A0, $B2F8, 7:$892F); such reads are left out of the table.
