// probe.cpp - exploratory measurements on the real ROM (frame phase, RNG reads, speed)
#include "tet.h"
#include <ctime>
int main(int argc, char **argv) {
  auto rom = Tet::load(argv[1]); int music = argc > 2 ? atoi(argv[2]) : 3, level = argc > 3 ? atoi(argv[3]) : 9;
  Tet t; bool ok = t.start(rom.data(), music, level);
  printf("start ok=%d frame=%lu state=%02x music=%02x level=%d lastvbl phase=%ld clk after movie frame start, div16 at vbl=%04x\n", ok, t.frame, t.state(), t.rd(H_MUSIC), t.rd(H_LEVEL),
    (long)(t.g.last_vblank_t % CLK_FRAME), (uint16_t)(t.g.last_vblank_t + t.g.div_off));
  uint32_t seen = 0; t.g.div_reads = 0; uint64_t lastjoy = 0;
  for (int f = 0; f < 400 && t.state() == 0; f++) {
    // single-step this frame to find the time of joypad reads relative to the movie frame
    t.movie.push_back(0); gb_set_joy(&t.g, 0); uint64_t s = t.frame * (uint64_t)CLK_FRAME, e = s + CLK_FRAME; long firstp1 = -1, isr = -1, wait = -1;
    while (t.g.t < e) { uint16_t pc = t.g.pc; if (pc == 0x40) isr = t.g.t - s; if (firstp1 < 0 && t.g.p1sel != 0x30) firstp1 = t.g.t - s; if (isr >= 0 && t.g.ime && wait < 0 && gb_peek(&t.g, 0xFF85) == 0 && firstp1 >= 0 && t.g.p1sel == 0x30 && gb_peek(&t.g, pc) == 0xF0 && gb_peek(&t.g, pc + 1) == 0x85) wait = t.g.t - s; gb_step(&t.g); }
    t.frame++;
    if (f < 6 || t.g.div_reads != seen) {
      printf("f%3d isr@%ld joy@%ld wait@%ld lock=%d dropT=%d T1=%d y=%02x spr=%02x prev=%02x next2=%02x", f, isr, firstp1, wait, t.rd(H_LOCK), t.rd(H_DROPT), t.rd(H_T1), t.rd(A_ACTIVE + 1), t.rd(A_ACTIVE + 3), t.rd(A_PREVIEW + 3), t.rd(H_NEXT2));
      for (; seen != t.g.div_reads; seen++) printf(" [div@+%ld pc=%04x d16=%04x]", (long)(t.g.div_read_t[seen & 7] - t.g.last_vblank_t), t.g.div_read_pc[seen & 7], t.g.div_read_d16[seen & 7]);
      printf("\n");
    }
  }
  (void)lastjoy; clock_t c = clock(); int n = 20000; for (int i = 0; i < n; i++) t.step(0);
  printf("speed %.0f frames/s, state now %02x\n", n / ((double)(clock() - c) / CLOCKS_PER_SEC), t.state());
}
