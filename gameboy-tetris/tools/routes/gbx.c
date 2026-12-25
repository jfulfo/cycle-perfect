// gbx.c - the gb-sim core plus one extra entry point: let the hardware run one
// M-cycle while the CPU does nothing (used to place the picture anywhere at hand-off).
#include "gb.c"
void gb_idle_tick(GB *g){ tick(g); }
