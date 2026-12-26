# Donkey Kong emulator for the searches

Used by `donkey-kong-score/search` and `donkey-kong-22-6/search/recording`. It is a research program as it was used, not a finished product.

- `dk.h`: the main board of Donkey Kong (US set 1) as one C header. Our own code, hardware behaviour after MAME's `dkong.cpp`, `dkong.h`, `dkong_v.cpp` and `i8257.cpp`, and for `-DREALW` after Nintendo's drawing TKG4-13.
- `snd.h`: the sound processor, and how MAME 0.289 divides time between the processors. That decides how long a sprite copy takes in MAME. Our own code, the processor after MAME's `mcs48.cpp` and `mcs48.h`; the division of time was fitted to recordings of what MAME does.
- `LICENSE-MAME.txt`: the authors of those files of MAME and their license, BSD-3-Clause.
- `movie.h`: movies as two bytes for each frame (IN0, IN2) from power-on.

The Z80 core is in [`donkey-kong-22-6/src`](../../../donkey-kong-22-6/src) (`z80.h`, `z80core.inc`). **That folder has an older and smaller `dk.h` too**, so this folder must come first: `gcc -I tools/search/donkey-kong-emulator -I donkey-kong-22-6/src ...`. The `build.sh` files do that.

The files of your own ROM set are read from the folder `DKROM`, or from `rom`: the four program files, and for the timing of MAME also the sound files `s_3i_b.bin` and `s_3j_b.bin`.

| build | model |
|---|---|
| `-DFIXED` | a sprite copy always holds the processor for 8n+4 clocks, no sound processor; the model of the Lean proof in `donkey-kong-score/loop/proof` |
| `-DFIXED -DREALW` | with the waits at the video memory, the model of `donkey-kong-score/loop/real.cpp`; settings in the environment: `PH`, `XW`, `NM`, `HV` |
| `-DFIXED -DREALW -DNSET=4 -fms-extensions` | four settings of that model side by side |
| `-DWITH_SND`, which many programs set themselves when `-DFIXED` is not given | the timing of MAME 0.289, with `snd.h` |

**Another version:** for the game with 3,002,800 points we had a faster `snd.h`, which played two loops of the sound program as C code. That is a translated piece of the game's program, so it is not here. This one is the plain version, which was used for Donkey Kong 22-6; it is slower.
