These are the research programs as they were used, not a finished product; the proof does not depend on them.

# Dragster: two comparisons with other emulators

The search is already in [../tools](../tools): `measure.c` follows every state of the race, and `gen_best.py` and `gen_cert.py` write the race and the certificate. Here are the comparisons. They need your own dump of the NTSC cartridge, SHA-1 as in [../README.md](../README.md). No graphics card.

| program | what it does |
|---|---|
| `xs.c` | plays random races in Stella and writes inputs, RAM and registers of every frame. Linux: `gcc -O2 -w xs.c -o xs -ldl`. It reads places in the saved state of Stella's libretro core 6.2.1, so another version may not work. Stella is not here |
| `XStella.lean` | runs the processor of the proof on the same inputs and compares all 128 bytes of RAM and the registers |
| `mame/dragall.sh`, `mame/drag.lua` | the best race in MAME 0.289, buttons only, with both phases of the first frame, and five races with one changed button. `MAME=program sh mame/dragall.sh ROM OUTDIR` |
| `mame/best0.rle` | that race, our own input: pairs of a count and a state (1 gas, 2 stick to the left); each state is held for two frames |

Build `xs` in this folder. Then, in the folder above: `lake build xstella`, and

```sh
search/xs STELLA.so ROM 101 100 2>/dev/null | .lake/build/bin/xstella ROM 153
```

With `flipL=501` after the 100, one input is written down wrongly on purpose, and a difference must appear.

## State

Status: tests. Both programs were compiled. In a short run of 6 power-ons, 8,329 frames had no difference, and the control showed one. MAME showed 5.57 for the race. The large run, 3,401,904 frames, is in the table in [../README.md](../README.md#tests). Two runs of `xs` with the same number need not be the same, because Stella fills the RAM at random. In MAME the change in step 244 comes too late to matter: 5.57 again; the other four are slower.

**Missing:** a second emulator of the game, written by a reviewing agent, and small programs for one difference that came from our own record of the inputs; a disassembly.
