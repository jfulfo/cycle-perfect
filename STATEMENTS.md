# Every claim in one sentence

State of 25 December 2026. Everything here was made by AI agents (Claude). **No person has checked it yet.** No console or arcade machine was used.

**TESTED** means: played in emulators, with controls; not proved. **PROVED (kernel only)** means: a proof about our model of the machine, every step checked by Lean. **PROVED (trusts compiler)**: the same, but some large computations ran as compiled code. Models were tested, not proved. If a sentence here and a file `Statement.lean` differ, that file counts.

## Pac-Man

All games run on the original 1980 program (MAME set `pacman`) in stock MAME 0.289.

| claim | label | main limit |
|---|---|---|
| A tool-assisted game scores 3,350,560 on one coin, beating the record score of 3,333,360 by 17,200, by five wrong additions of the game, on levels 9, 12, 15, 16 and 18. | TESTED | In the emulator only: a real board probably has wait states that MAME leaves out; if so, the recording would not work there as it is. We think that no person can play it. |
| A tool-assisted game on one coin scores 3,337,960 by one wrong addition on level 16, and another one 3,335,360 by one on level 8. | TESTED | The same. |
| With five more coins during play, a tool-assisted game scores 3,350,500. | TESTED | The same. A separate category, because the coins cause the wrong additions. |
| We found no earlier report of this bug. | search of 24 December 2026 | Not seen: the Fandom wiki, Reddit and three forums. On another machine, whose program and maximum are different, 3,338,420 was claimed in 2020. |

Not claimed: that any of these scores is the highest possible, that the recordings work on an arcade machine, or that nobody knew the bug.

## Dragster

| claim | label | main limit |
|---|---|---|
| On the NTSC cartridge no legal race shows less than 5.57 seconds, and 5.57 is reached, in our model of the console. | PROVED (kernel only) | Legal means: neither a false start nor a blown engine. The time itself was known before. Another machine-checked proof appeared on 24 December 2026 (US time), before ours. |

## Game Boy Tetris

| claim | label | main limit |
|---|---|---|
| For every start-up state in a large set there are button presses with which the original cartridge is, from some point on, never game over and completes rows again and again, in our model of the console. | PROVED (trusts compiler) | The buttons depend on the start, which nobody can see on a console. |
| For the documented start of DMG-CPU A/B/C one list of buttons, in this repository, does it. | PROVED (trusts compiler) | One exact start-up timing. |
