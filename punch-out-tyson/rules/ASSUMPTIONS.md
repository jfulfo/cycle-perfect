# What the search assumes about the game

For someone who repeats the search from nothing. Words and places in the game's own code only. US cartridge, fight against Tyson, round 1. All cells and code places are hexadecimal; numbers of points, frames and seconds are decimal unless marked. Places from $8000 to $9FFF have their bank in front.
Each answer is marked **EXACT**, **MORE** (allows more than the game: safe for a lower limit) or **LESS** (allows less: could hide a faster fight). READ = read in the code, TESTED = tried on samples; neither is a proof.

## 1. Buttons: MORE
- In every picture any setting is allowed, whatever was pressed in the picture before.
- D2 (directions): all 16 values of the low half, also opposite directions. D4, D6, D8, DA: A, B, Start, Select held or not. D0 is the same buttons in one byte.
- The marks D3, D5, D7, D9, DB are free too, not derived from a history: for a button that is held either "new" (81) or "old" (01).
- That is 2,592 settings a picture. The search plays 21 of them in the fight, 22 in counts. That these give the same outcomes as all 2,592 is TESTED: the independent check made the whole closed set, all 27 lists with every arrival and the 10 lists across 1:30 again with all 2,592, with no difference. The 6,555 ordinary lists were made again with the 21 only.
- D1 (second pad) is read at $B03C and stored in DC-DF. I found no reader of DC-DF. READ.
- The first 3 pictures after the bell are played without buttons. **EXACT:** in the first 38 pictures none of the 2,592 settings changes anything (whole memory compared, without the buttons themselves, random numbers, stack and sprites), and no random decision is made. At picture 39 there are 18 different memories. TESTED completely, from both starts (`tools/first3.cpp`).

## 2. $3B1, compared at $B2CC when Mac falls: held at 0, EXACT for round 1
- The number it is compared with stands in the table at $987C, at place $3C1 + 1. $3C1 is 0 at Mac's first fall. That fall leaves 2 there and getting up adds 0A ($B4D3), so it is 0C at the second.
- Places 1 and 0D of the table both hold 0. "At least 0" is always true, so $3C3 becomes 7, then 8, and never 7F.
- The 3C is at places 0B and 17. They would be used only if $3C1 were 0A or 16. If you see one of these in round 1, my answer is wrong: please report it.
- Mac's falls are not counted. At every fall of his both $3C1 = 0 and 0C are tried: MORE. His third fall ends the fight as lost ($B2AE).

## 3. Tyson's health: not in the compared state, MORE
- The search adds up the damage of the landed hits since the bell or since he last got up. The damage of one hit is what the game's own code takes away (1 to 5 points; more would stop the search).
- "Damage is enough": the sum has reached 96 before his first fall, 56 before his second, 40 before his third. 56 and 40 are the least health he can get up with after the first and the second fall.
- Then he **may fall or stay up**. If he stays up, any later hit is enough again. This covers every larger get-up health and every point won back.
- Winning back 4 (called at 7:$815A, done at 7:$8530) is left out of the sum.
- An earlier version forced him to fall when the damage was enough. That was a mistake.
- Mac's health: each hit is tried with 60 (hex) and with his last point, so he may fall at any hit that hurts him. At $B338 (is Mac's health exactly 60?) both answers are tried.

## 4. $18 and $1E: MORE
- $18 is not kept. Each random decision is free by itself, also several in one picture:
  - yes or no with a chance ($AEAB, $AEC8, $AECE, 7:$910B, 11:$85E2): both answers, except where the chance is 0 or certain.
  - one of 8 at $B1E3 (next script), $B344 (his get-up health), $B37C (length of the count): all 8.
  - the sign at $B212: both.
- **LESS, on purpose:** while Mac stands ($50 = 1) the decision at 11:$85E2 is not free. It picks his breathing picture only. READ, TESTED.
- $1E is neither kept nor counted. Its readers draw, colour or belong to the crowd and the score, and are left out. READ.
- Other readers of $18 ($A809, $BBE4, 7:$8B00) would stop the search. None was reached.
- Tyson's guard: while he stands idle (act 1 in his standing script, $AC = 1), a change on its way may take effect in any picture, not only at his next one ($C4FA).

## 5. Clock frame: EXACT
- Frame 0 is the bell: the first picture with $04 = FF, $00 = 01, $300 = 01.
- The number grows by 1 in each picture that begins with $301 = 0 and $300 = 1. It stands during counts and for some pictures after a hit.
- After n frames the digits show n x 1273 / 256 hundredths of a second. Checked against the game for the first 10 pictures and around 1:30.
- The fight ends in the picture in which Tyson's health becomes 0 for the third time. That picture's own frame is counted.
- The claim to be checked is "no fight ends at frame 2,382 or earlier"; 2,382 is included. The published run ends at 2,383, where the clock stands at 118.498 seconds (1:58.50, rounded).

## 6. Timed events ($31/$32): EXACT, none is free
- $311 is C0 minus the seconds. An entry with a time waits until $311 is equal to it ($B075). Entries of D0 and above do not wait.
- From the bell $31/$32 = 9922, and the first time is 1:30. Measured with the clock running:

| Clock frame | What changes |
|---|---|
| 1,810 | $500 = C3 (was A1), $501 = 99 (the same as before) |
| 1,811 | $5C5 = 2 (was 1) |
| 1,812 | $37 = 80 |
| 1,813 | nothing; the list then waits for 3:00 |

- There is no other event before 3:00.
- While looking for all possible states I let the event come in any picture in which the clock runs: MORE. In the search for the fastest fight it comes at 1,810 exactly.
- Between events the digits of the clock are taken to change nothing in the fight. READ.

## 7. Counts
- Every count is played out by the game's own code, with free buttons and luck. The clock stands. No result was assumed; these came out.
- **After a fall of Mac:** Mac has 28, 40, 50 or 60 (hex). Tyson's health is unchanged. Mac's act is 10 to 15, his script place 9D16 with $53 = 51. Tyson is in act 41, place 9744, $93 = 16. $36 = 02.
- **After a fall of Tyson:** he has 38, 48, 50 or 58 (hex) after the first, 28, 40, 48 or 50 after the second. His act is 0D to 10, place 9744, $93 = 10. Mac is in act 41, place 9D16, $53 = 51, and keeps his health. $36 = 01.
- After both: no star, Mac not tired ($BC = 1), $328 and $32A = 0. Hearts: see 9.
- **MORE:** after a fall of Tyson the search may go on from any state that some count over him can end in, not only from those of this fall. Before and after 1:30 are kept apart. The same holds for falls of Mac.
- **Ten count over Tyson:** not assumed away and not counted as an end. It would stop the search. It never came: at his first two falls the length is one of 8 values ($B37C), and he gets up with each.
- Mac may stay down. That fight is lost and dropped.

## 8. Tyson's acts: none is assumed never to occur
- They came out of the search. In a sample of 53,456 states I saw 01, 05 to 15, 17, 1C, 1D, 40 and 41. That is a sample, not a list of the whole set.
- $BA is not assumed to be 0: it runs as in the game, and a value other than 0 would stop the search. $C4C7 clears it when act 1 begins. Only the script of act 19 gives it another value, and act 19 never came. READ, by another reader.
- The same holds for $3CB (instant knockout), which stayed 0, and for $3B0 = 0E, which would start a combination of punches ($B3B4).

## 9. Stars and hearts
- **Stars: none, EXACT if this is right:** $342 and $343 are 0 at the bell. A star can start only at 7:$83E4: when $347 has counted down (FF at the bell, so at the 255th hit), or by luck when Mac has a star already. $347 is held at FF. A star that starts would stop the search. READ.
- **Hearts: MORE.** Their number is held at 15, as at the bell. At every loss (7:$843E) while Mac is not tired, they may run out or not. When he is tired already, a loss changes nothing, as in the game.
- **Being tired ($BC = 0) and the way back ($328, $329, $32A): EXACT,** kept in the state and run by the game's code.

## 10. Where something is forced, ruled out or merged
**Waiting**
- Before 1:30 every arrival picture at every state is kept. "Later is never better" is **not** assumed there.
- After 1:30 only the first arrival at a state is kept, for the same damage and the same number of falls. Nothing there depends on the clock any more before 3:00. READ.
- Lists of next hits are finite. Whatever lies beyond a list is bounded by the best of all possible hit states, with 5 points for the first hit. It is not dropped.
- Lines are cut off when a lower bound for their end is above 2,382. This needs that the same rest of a fight, started later, never has a smaller bound. Checked by number in the run.

**Merged states that are not equal**
- The rules in `TABLE.md` (same folder), sections 1 and 2, and all cells outside its section 3.
- $4A (countdown while he is stunned) is treated in two ways:
  - **Closed set: free.** Kept only as 0 or not 0. It may run out in any picture and may last as long as wished: MORE.
  - **Counts: free only downwards.** If it is not 0 in the picture of the fall, it is set to FF there, once. From then on the game's own code counts it down, and it may also run out in any earlier picture. It does **not** last as long as wished: at the end of every count it was 0 (a value other than 0 would have raised an alarm). This is still MORE than the game, because no real value is above FF (seen: at most 40).
    - An earlier version of this paragraph said "as long as wished" for counts too. If it is really never allowed to run out, a count over Mac can end with $4A not 0. Our 672 stored results contain no such state.
    - The independent check, which lets it last, finds 192 such states. Each equals one of our 672 in every other compared cell.
    - In the exact game that never happened. TESTED by the independent check: 12,028,024 states with the countdown running, played with its exact value from all stored hit states that have it. Mac never falls while $4A is not 0.
    - The counts of the independent check reach 384 of the 672 stored results. The other 288 are extra. They are harmless: every one is one more state from which a fight may go on, and more possible fights can only make a lower limit lower, never higher.
  - **Who reads it.** The game reads $4A at $C31D, $C4ED, $C80C, 7:$81C8, 7:$838B and 11:$82E3. Five of these only ask "0 or not"; $C4ED counts it down by one in each running picture and clears $4B and $4C when it reaches 0. READ.
  - **Lists of next hits, bounds and the 30-frame comparison: exact.** The value is the one the game has, and the game's own code counts it down. Nothing is added and nothing is left out: EXACT.
  - **At a hit** $4A is part of the state, with its real value: 20 after a hit that stuns (7:$81E8, 7:$83A1), else 0. Any other value would have raised an alarm; none did. After a count it is 0 (same alarm). So the closed set gives the hit states with their exact $4A, although it was free on the way there.
- States whose possible futures over the next 30 frames agree count as one class, and the list of one member is used for all. "Agree" means: the same hits (frame, damage or Mac's fall, and all compared cells after it), and the same set of states at the end of the 30 frames. $4A is compared exactly in both. From equal sets everything later is equal, so one list is right for every member, also if the members themselves began with different $4A. In fact they never do: in none of the 6,555 classes do two members differ in $4A (counted over all 35,389 states: 11,856 with 20, 23,533 with 0).
- That merging is not done where 1:30 falls into the 30 frames, unless the distance to it is the same too. A state with nothing left at the end of the 30 frames is never merged.
- States are compared by 64-bit check numbers, and the futures of a class by two such sums and the number of states. Two different ones with the same numbers would go unnoticed.

**Forced or ruled out**
| Place | Why the game cannot do better otherwise | How sure |
|---|---|---|
| His third fall ends the fight | $B2FD counts his falls, compared with 3 | READ |
| Mac's third fall, Mac counted out | the fight is lost | READ |
| Both hurt in one picture | would stop the search; never came | checked in every picture |
| Two starts | the plain password bell, and the same bell with other values in cells left over from before it. Full search from both. Other starts were tested only in part | **LESS** |
| Sound, drawing, crowd, colours, score | their code is skipped; it is taken to write nothing that the fight reads | READ, TESTED; **LESS** if wrong |
| A picture that takes the machine too long | costs real time, but no clock frame | READ |

## 11. What stands in a left-out cell when the search plays the next picture
**$15 is always B0, never 00.** B0 is its usual value in the real game (62,115 of 70,851 pictures).
- $15 is not in the compared state at all, in any act: every picture starts with B0. That goes further than rule 1 says.
- Why it does no harm: 11:$8385 adds between -16 and +8 (decimal) in one picture. From B0 that never gives 0, and from the real values (8C to D0 in my samples) it does not either, so 11:$8389 always goes the same way. TESTED on 1,025,762 pictures.
- 00 would be a wrong version of the rule, and fails when tried.

**Cells that are never compared** (outside section 3 of `TABLE.md`) hold their value from one fixed picture: the third after the bell of the start, played without buttons.

**Compared cells that a rule leaves out** hold 0, except these:

| Situation | Cells and their values |
|---|---|
| Mac stands and breathes (rule 1) | 52 = 1E, 53 = 16; the others 0 |
| Tyson stands (rule 2) | 92 = 08, 93 = 16; the others 0 |
| always (rule 3) | B0 = 87, B1 = B6, 70 = 58, 71 = 00 |
| Tyson falls (rules 21 and 24) | played with 3C9 and 3CA = 0 and 0, and again with 8 and 1 |
| Mac falls | played with 3C1 = 0, and again with 0C |
| in the picture of a fall (F1, F8) | 15 = B0 if $50 >= 80, otherwise its real value; with Tyson down 3C9 = 8, 3CA = 1 |
| 4A not 0 | closed set: 3 (does not run out in this picture) and 1 (runs out). In a count FF once, in the picture of the fall; then it is counted down as in the game, and may run out earlier. In the lists and the 30-frame comparison: nothing is put in, the real value stays |

0 is not always a value that real play has in that place, for example 94/95 = 0 or 54/55 = 0 when a new act has just been chosen. The rule claims that the cell is written before it is read. If you see a read before that, it is a fault: please report it.

**Values held in every picture of the fight:** 390 = 1, 391 = 392 = 60, 398 = 399 = 40, 397 = 0, 321 = 322 = 0, 323 = 1, 324 = 5, 347 = FF. For 391/392, 398/399 and the hearts see 3, 9 and 12.

## 12. Shown and real health: EXACT
- 7:$881E is not skipped. It runs in every picture, as the game's own code.
- 7:$8507 and 7:$8530/$8535 read the shown health (392, 399) and write the real one (391, 398).
- At the start of each picture the search sets **both** cells of a fighter to the same value: Mac 60 or 1 (30 as well when Tyson falls), Tyson 40 or 1.
- The game gives the same: 7:$881E comes before the damage in the same picture, so they are equal when the damage is taken.
- TESTED with the whole memory, nothing held or left out: the bar routine ran in all 1,025,762 pictures. The shown health was read 2,616 times for damage or winning back, always after the bar routine of that picture, and was equal to the real one each time.
- Control with 7:$881E switched off: 178 of 241 damages were taken from an old number.
- Real game, 70,851 pictures: the two differ at the end of 72 pictures, never in two running. That is harmless, because the next picture copies first.

## 13. The 21 button settings, as bytes
D1, DA and DB are 0 in all of them. Number 22 is used in counts only.

| No. | D0 all | D2 directions | D3 mark | D4 A | D5 mark | D6 B | D7 mark | D8 Start | D9 mark | In words |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 00 | 00 | 00 | 00 | 00 | 00 | 00 | 00 | 00 | nothing |
| 2 | 80 | 00 | 00 | 80 | 81 | 00 | 00 | 00 | 00 | A new |
| 3 | 88 | 08 | 01 | 80 | 81 | 00 | 00 | 00 | 00 | up old, A new |
| 4 | 40 | 00 | 00 | 00 | 00 | 40 | 81 | 00 | 00 | B new |
| 5 | 48 | 08 | 01 | 00 | 00 | 40 | 81 | 00 | 00 | up old, B new |
| 6 | 10 | 00 | 00 | 00 | 00 | 00 | 00 | 10 | 81 | Start new |
| 7 | 01 | 01 | 81 | 00 | 00 | 00 | 00 | 00 | 00 | right new |
| 8 | 02 | 02 | 81 | 00 | 00 | 00 | 00 | 00 | 00 | left new |
| 9 | 04 | 04 | 81 | 00 | 00 | 00 | 00 | 00 | 00 | down new |
| 10 | 08 | 08 | 81 | 00 | 00 | 00 | 00 | 00 | 00 | up new |
| 11 | 01 | 01 | 01 | 00 | 00 | 00 | 00 | 00 | 00 | right old |
| 12 | 02 | 02 | 01 | 00 | 00 | 00 | 00 | 00 | 00 | left old |
| 13 | 04 | 04 | 01 | 00 | 00 | 00 | 00 | 00 | 00 | down old |
| 14 | 08 | 08 | 01 | 00 | 00 | 00 | 00 | 00 | 00 | up old |
| 15 | 09 | 09 | 81 | 00 | 00 | 00 | 00 | 00 | 00 | up and right new |
| 16 | 0A | 0A | 81 | 00 | 00 | 00 | 00 | 00 | 00 | up and left new |
| 17 | 0C | 0C | 81 | 00 | 00 | 00 | 00 | 00 | 00 | up and down new |
| 18 | 18 | 08 | 01 | 00 | 00 | 00 | 00 | 10 | 81 | up old, Start new |
| 19 | 09 | 09 | 01 | 00 | 00 | 00 | 00 | 00 | 00 | up and right old |
| 20 | 0A | 0A | 01 | 00 | 00 | 00 | 00 | 00 | 00 | up and left old |
| 21 | 0C | 0C | 01 | 00 | 00 | 00 | 00 | 00 | 00 | up and down old |
| 22 | 80 | 00 | 00 | 80 | 01 | 00 | 00 | 00 | 00 | A old |

What to test: from any state that can occur, the set of outcomes over all 2,592 settings (all luck) must equal the set over these 21. The order of the settings does not matter, only the set. In a count: all 22.
