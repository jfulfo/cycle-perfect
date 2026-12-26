# Helpers for the Pac-Man searches on a graphics card

These are the research programs as they were used, not a finished product; the recordings do not depend on them.
Used by `pac-man/search` and `pac-man-joystick/search`.

| file | what it is |
| --- | --- |
| `gpu.hpp` | opens the graphics driver, compiles the programs for the card when the search starts, and stops when the card reaches 83 degrees |
| `conv.h` | changes a state of `model2.h` into the short form that the card uses |
| `exact.c` | plays what the card finds again in the emulator (`../pacman-emulator`) and measures the moment of the addition |

They need Linux (or WSL), an NVIDIA card with its driver, and NVIDIA's runtime compiler (package `nvidia-cuda-nvrtc`, not included).

- `NVRTC`: folder of that package with `include/nvrtc.h` and `lib/libnvrtc.so.13`; needed to build and to run.
- `CUDADRV`: path of the driver's `libcuda.so`, if it is not found by itself.

The code is compiled for cards of the RTX 40 series (`sm_89`, in `gpu.hpp`). We used no other card.
