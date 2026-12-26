# Pac-Man emulator, shared by the four Pac-Man results

These are the research programs as they were used, not a finished product; the recordings do not depend on them.
Used by `pac-man/search`, `pac-man-joystick/search`, `pac-man-fastest/search` and `pac-man-board/search`.

| file | what it is |
| --- | --- |
| `pm.h` | our emulator of the Pac-Man board, exact to the processor cycle, without the board's wait states. A movie is two bytes for each frame, the two input ports |
| `z80.h`, `z80core.inc` | our Z80 |
| `model2.h` | our exact model of one level of play, much faster than the emulator. The searches run in it, the emulator checks what they find |
| `bot.h` | a random player for the model, used by the comparisons |

There is nothing to build here: the programs include these files. They read the ROM when they start.

- `PMROM`: folder with your own files `pacman.6e`, `pacman.6f`, `pacman.6h`, `pacman.6j` of the set `pacman`. No ROM and no table from it is included.
- `DIP`: the switches as a hexadecimal byte: `C9` factory setting, `CD` five lives, `ED` the setting of the first searches (default).

`pac-man-board/` in this repository has a later version of the same emulator, with the wait states of the board.
