# How to look up a real picture in the data of the search

`tools/export.sh` writes all files to `local/format/`. They come from the game: do not pass them on.
Cells and values are hexadecimal; places in a record, sizes, frames and points are decimal. All numbers in the files are little-endian.
"State" means 193 bytes: 1 byte for the part of the fight, then 192 cells.

## 1. Files

| File | Holds | Record |
|---|---|---|
| `set.tab` (1 GB) | the closed set, **check numbers only** | 134,217,728 places of 8 bytes; 0 = empty; 75,057,105 used |
| `set.hit` | all 35,252 hit states | 193 bytes |
| `set.smp` | a sample of the closed set, about 1 in 4,096, in full | 193 bytes |
| `set.rs` | all 672 results of counts | 196: part of the fight, who fell (0 Tyson, 1 Mac), 192 cells, Tyson's health, Mac's health |
| `states.bin` | the 35,389 states the fight search knows: hit states, states after counts, start | 195: state, then its class (2 bytes, counted from 0) |
| `classes.bin` | one state for each of the 6,555 classes, in the order of their numbers | 193 bytes. 0 to 3,226 before 1:30, 3,227 to 6,554 after |
| `bounds.bin` (1.3 MB) | for each class the least frames to lose d points | 97 numbers of 2 bytes, for d = 0 to 96 |
| `best.txt` | best values over all states, see 4 | text |
| `examples.txt` | 4,000 bounds as the fight search gave them, to test your own formula | text |
| `fight.p`, `.p.60`, `.p.120`, `.p.240`, `fight.start` | lists of next hits, first arrivals | see 5 |
| `fight.a`, `.a.30`, `.a.60` | lists with every arrival picture ("all") | see 5 |
| `fight.x`, `.x.30`, `.x.60`, `.x.120` | lists across 1:30 ("crossing") | see 5 |
| `fight.rs`, `fight.m`, `fight.mx` | results of counts including those near 1:30; working files for merging. You do not need them |

**The closed set does not hold the states themselves.** You can ask whether a state is in it, but not list it.

## 2. From a real picture to a state

**When to read the memory:** after a picture, when the program is back in its waiting loop. If a picture takes the machine too long, wait for it.

**Before the fight:** this depends on the start of the search that made the data.
- **Plain password bell** (`tools/repeat.sh` as on the page): nothing to do. `$3D` is 00 at the bell and never changes.
- **Changed bell** (our first run, p4): it had other left-over values. Set these cells at your bell, then nothing has to be excused:
`$3A = 1E`, `$3B = EA`, `$3C = 99`, `$3D = 55`, `$580 = 06`, `$581 = 04`, `$582 = 01`, `$583 = 04`, `$585` to `$587 = FF`, `$588 = 80`.
Without that, the first 35 pictures of a fight are missing in the set, and later only `$3D` has to be set to 55 before each lookup.

**Steps, in this order, on a copy of the memory:**
1. Held cells: 398 = 40, 391 = 60, 323 = 1, 324 = 5, 321 = 322 = 0, 397 = 0, 390 = 1. If 347 is above 8: FF. 3D = its value at the bell: 00, or 55 for the changed bell.
2. If 00 = 1, the low half of 36 is not 0 and 36 is below 80: 37, 39, 3A, 3B, 3C = 0. This holds with a standing clock too.
3. **Only if the clock runs (301 = 0):** the rules of `TABLE.md`, section 1, numbers 1 to 24 in that order. A left-out cell gets 0, or the value in section 11 of `ASSUMPTIONS.md`.
   - "Tyson stands" in rule 2 means: 90 = 1, AC = 1, 93 at least 12, 94 = 5D, 95 = 8D.
   - Rules 1, 6 and 14 look at the whole byte $50 or $90: 87 is not 07, and 81 is not 01.
   - Rule 10 uses 94/95 as they are after rule 9.
   - Rules 21 and 24: 3C1, 5D2, 3C9, 3CA = 0.
4. **If the clock stands (301 not 0):** do not apply the rules again, but do not take the real values either. See below.
5. First byte: 0 if the clock frame of this picture is below 1,810, otherwise 1. Then the 192 cells in the order of section 3.
6. For the closed set only: if 4A is not 0, put 3. For `states.bin` and `set.hit` leave 4A as it is.

**Standing clock.** Cells erased in the last picture with a running clock stay erased until the game writes them. So start from the finished state (after step 3) of the picture before and go through the 192 cells:
- If the real cell has not changed since the picture before, keep the value of the state before.
- If it has changed, take the new real value.
- `$3B1` is counted up, so add the real change to the old value.
- Then do steps 1 and 2 again.

I first left this out, and all 1,488 pictures with a standing clock were missing. With it all are found.

## 3. Order of the 192 cells

The place counts from 1; place 0 is the part of the fight. Not in rising order at the end.

| Places | Cells | Places | Cells | Places | Cells |
|---|---|---|---|---|---|
| 1 | 00 | 62-71 | B4-BD | 111-114 | 4D0-4D3 |
| 2 | 05 | 72-76 | C0-C4 | 115-121 | 4FD-503 |
| 3-5 | 30-32 | 77 | CF | 122-137 | 580-58F |
| 6-13 | 36-3D | 78-79 | 300-301 | 138 | 5AF |
| 14-16 | 4A-4C | 80-84 | 320-324 | 139-143 | 5B8-5BC |
| 17-23 | 50-56 | 85-87 | 328-32A | 144 | 5C5 |
| 24-27 | 58-5B | 88-91 | 340-343 | 145 | 5D2 |
| 28 | 68 | 92-93 | 347-348 | 146 | 344 |
| 29-30 | 6A-6B | 94-95 | 390-391 | 147 | 4D |
| 31-32 | 70-71 | 96-97 | 397-398 | 148-153 | C5-CA |
| 33-36 | 74-77 | 98 | 39E | 154 | 3C9 |
| 37-39 | 7D-7F | 99-100 | 3B0-3B1 | 155-164 | 504-50D |
| 40-53 | 8E-9B | 101-106 | 3C0-3C5 | 165-178 | 520-52D |
| 54-56 | 9D-9F | 107-108 | 3CA-3CB | 179-192 | 560-56D |
| 57-58 | AB-AC | 109 | 3D2 |  |  |
| 59-61 | AF-B1 | 110 | 3E5 |  |  |

## 4. Check number and lookup in `set.tab`

1. Take the 193 bytes and fill up with 0 to 200. Read them as 25 numbers of 8 bytes, lowest byte first.
2. All steps are taken modulo 2 to the 64. Start with h = 9E3779B97F4A7C15.
3. For each of the 25 numbers: h = h xor the number; h = h times FF51AFD7ED558CCD; h = h xor (h shifted right by 32).
4. At the end: h = h times C4CEB9FE1A85EC53; h = h xor (h shifted right by 29). If h is 0, take 1.
5. Look at place (h modulo 134,217,728). If h stands there, the state is in the set. If 0 stands there, it is **not**. Otherwise go to the next place, after the last to the first.

Test: every record of `set.smp` must be found.
By chance a wrong state is found about once in 250 billion lookups.

## 5. Bounds and lists

**What is kept with a state**

| | |
|---|---|
| Closed set | nothing: no layer, no earliest frame, no way there. Before or after 1:30 is the first byte of the state. `$3D` has its value from the bell in every state (00, or 55 for the changed bell) |
| Hit states | only the state right after a landed hit with Tyson still up. Not the damage, the frame or the health |
| Fight search | states with frame, damage still needed and number of falls exist only while it runs. They are not stored |

**Frames to lose points (`bounds.bin`).** Row = class, number d = least clock frames from this state until Tyson has lost d more points. Falls of Mac are included and cost no frames.
- Valid if start and end are on the same side of 1:30 and Tyson does not fall in between.
- **Your best test:** for any two hits of a real fight on one side of 1:30, with no fall of Tyson between them, the frames between them must be at least number d of the first one's class. d is all damage after the first hit, up to and including the second. One case below refutes the bounds.

**Bound for the end of the fight.** Known: class c of the state, clock frame t, points still needed X (1 to 96), falls of Tyson so far f (0, 1, 2).
- X is 96, 56 or 40 (for f = 0, 1, 2) minus the damage since the bell or since he last got up. **If that is 0 or less and he still stands, X = 1.**
- From `best.txt`, for d points: `up0`, `up1` = best state after a fall of Tyson, before and after 1:30. `best0`, `best1` = best of all states.
- R(0) = up1(56) + up1(40), R(1) = up1(40), R(2) = 0.
- **After 1:30:** bound = t + row c at X + R(f).
- **Before 1:30** the bound is the smallest of these. G(d) is row c at d:
  - for every d from 0 to X - 1 with t + G(d) at most 1,810: 1,810 + best1(X - d - 5, not below 0) + R(f);
  - if g = t + G(X) is at most 1,810: for f = 2 the value g itself. Otherwise the same bound again from frame g, with X = 56 or 40 for the next fall, f + 1, and G = `up0`.
  - If t is already 1,810 or more in this repeated step: t + best1(X) + R(f).
- `examples.txt`: class, frame, points needed, falls, bound. Your formula must give all 4,000.
- A real fight must never end before the bound of any of its hits.

**Lists.** One record after the other, each of its own length:
1. state (193 bytes) and 2 bytes: FFFF in "first arrivals" and "all"; in "crossing" the frames from this state to 1,810
2. three numbers of 4 bytes: frame of the first hit (9999 = none), the cut, the number n of entries; then 8 bytes you can skip
3. n entries of 201 bytes: frames from the state (4 bytes), damage (4 bytes), the state after it (193 bytes). Damage -1 means Mac falls; then only the first byte of the state counts.

- A list is complete up to **cut - 1** frames. A later hit is not a miss.
- If a class has several lists, take the one with the largest cut. A list may stand under any state of its class.
- **First arrivals:** a real hit after n frames must be there with the same damage and the same class of the state after it, at n frames or fewer.
- **All** and **crossing** lists exist only for states the search needed. There the frame must be exactly the same.

## 6. Which real pictures are NOT expected in the set

| Picture | Why |
|---|---|
| The first two after the bell | the search starts from the third |
| From the picture in which someone falls until the clock runs again with both on their feet | counts are searched separately; their states are not stored. The first picture after the count **must** be in the set, and in `states.bin` |
| After Mac's third fall, or when he is counted out | the fight is lost |
| After the third fall of Tyson | the fight is over |
| From 3:00 on (clock frame 3,620) | the next timed event |
| The first 35 pictures, if the left-over cells were not set | see 2 |
| Pictures read before the program is back in its waiting loop | not finished |

**Expected all the same, so a miss counts:**
- after enough damage, as long as Tyson stands: the set does not know his health
- after frame 2,382, up to 3:00: the set knows no frame limit
- with Mac tired, with any number of hearts, with any health of Mac
- with a standing clock, if you follow section 2

A star, a combination of punches or both hurt in one picture is a find in itself: my search says that they never occur.

## 7. My own test of this description

With a separate reader that uses only the steps above, on pictures of real play: about 53,000 of random play and 56,000 of the published fight with random departures. Most random pictures were counts.

| | |
|---|---|
| Pictures with a running clock | 42,225 found, 0 missing |
| Pictures with a standing clock | 1,488 found, 0 missing |
| First pictures after a count | 32 found, 0 missing |
| Hit states | 499 found, 0 missing |
| Left-over cells not set | 105 missing: the first 35 of each of 3 fights |
| Control: one bit of cell B5 wrong | everything missing |
| Hits in the lists | 471 there, 1 beyond its list, 0 missing |
| Pairs of hits against `bounds.bin` | 3,503, none faster; some exactly equal |
| Bounds of `examples.txt` | 4,000 of 4,000 |

Much of this is the published fight, or play that starts from it. Your thousands of other fights test far more.
