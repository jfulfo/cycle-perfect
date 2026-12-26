// play.cpp - warm-up: from power-on to level 20 with an empty field, by perfect-clear
// Tetrises planned on the logic model and checked against the real ROM on the core.
#include "plan.h"
static int fpd_of(const Tet &t) { return t.rd(H_FPD); }
static Queue queue_of(const Tet &t) { return { uint8_t(t.rd(A_ACTIVE + 3) >> 2), uint8_t(t.rd(A_PREVIEW + 3) >> 2), uint8_t(t.rd(H_NEXT2) >> 2) }; }
static int cells(const Tet &t) { int n = 0; for (int r = 0; r < 18; r++) for (int c = 0; c < 10; c++) n += t.rd(A_BOARD + 2 + r * 32 + c) != 0x2F; return n; }
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: play ROM OUT.warm [music 0-3, 3 = off]\n"); return 2; }
  auto rom = Tet::load(argv[1]); Planner pl; pl.init(rom.data()); if (getenv("MARGIN")) { pl.margin_lock = atoi(getenv("MARGIN")); pl.margin_clear = pl.margin_lock + 36; }
  int music = argc > 3 ? atoi(argv[3]) : 3;
  Tet t; int extra = 0; unsigned long vph = 0;                      // wait on the title screen until the first queue suits a clean start
  for (;; extra++) {
    if (extra > 400 || !t.start(rom.data(), music, 9, extra) || !t.pauseOnce()) { printf("menu failed\n"); return 1; }
    { Tet p = t; p.step(0); p.step(0); pl.T.div0 = uint32_t(p.g.last_vblank_t % CLK_FRAME) + p.g.div_off; vph = p.g.last_vblank_t % CLK_FRAME; }  // the LCD was switched on again: new vblank phase
    if (!pl.plan(queue_of(t), (int64_t)t.frame - 2, 1, fpd_of(t), 500, -1, queue_of(t), 0, 0.05, 2).empty()) break;
  }
  int64_t f = (int64_t)t.frame - 2; int first = 2;
  printf("game starts at movie frame %lu, vblank phase %lu\n", t.frame, vph);
  Queue q = queue_of(t); int mod = 0;
  while (t.rd(H_LEVEL) < 20) {
    int fpd = fpd_of(t); std::vector<Step> s;
    for (size_t K = 1500; s.empty() && K < 100000; K *= 4) s = pl.plan(q, f, 2, fpd, K, -1, q, 0, 0.05, first);
    if (s.empty()) s = pl.plan(q, f, 1, fpd, 20000, -1, q, 0, 0.05, first);
    if (s.empty()) { printf("module %d: no plan for queue %c%c%c\n", mod, PNAME[q.cur], PNAME[q.prev], PNAME[q.next]); return 1; }
    for (int i = 0; i < 10; i++) {
      auto in = pl.drop(s[i].q.cur, fpd).inputs(s[i].land); size_t k0 = first; first = 0;
      for (size_t k = k0; k < in.size(); k++) { t.step(in[k]); if (getenv("TRACE")) printf("%zu in=%02x y=%02x x=%02x s=%02x D=%d T2=%d lock=%d\n", k, in[k], t.rd(0xC201), t.rd(0xC202), t.rd(0xC203), t.rd(H_DROPT), t.rd(H_T2), t.rd(H_LOCK)); }
      if (getenv("TRACE")) printf("want o=%d dx=%d r=%d L=%d\n", s[i].pl.o, s[i].pl.dx, s[i].pl.r, s[i].land.L);
      int lk = t.rd(H_LOCK); if (lk != 2) { printf("module %d piece %d: model/emulator disagree on landing (lock=%d)\n", mod, i, lk); return 1; }
      int64_t land = t.frame - 1; uint32_t reads = t.g.div_reads; Tet p = t; int n = 0; while (p.g.div_reads == reads && n < 300) { p.step(0); n++; }
      int64_t nf = p.frame - 1; Queue nq = queue_of(p); bool clear = i == 9; int gap = nf - land;
      uint16_t d = p.g.div_read_d16[reads & 7]; int dt = int(p.g.div_read_t[reads & 7] - p.g.last_vblank_t);
      if (clear) { if (gap != pl.T.gap_clear || abs(dt - pl.T.off_clear) > 48) printf("clear path: gap %d frames, DIV read %d clocks after vblank (T was %d,%d)\n", gap, dt, pl.T.gap_clear, pl.T.off_clear); }
      else if (gap != pl.T.gap_lock || abs(dt - pl.T.off_lock) > 8) printf("lock path: gap %d, DIV read +%d\n", gap, dt);
      if (rng_piece(d, nq.cur, nq.prev) != nq.next) { printf("randomizer model wrong: d16=%04x cur=%c prev=%c got %c\n", d, PNAME[nq.cur], PNAME[nq.prev], PNAME[nq.next]); return 1; }
      int pred = pl.draw(nf, clear, nq.cur, nq.prev); if (pred >= 0 && pred != nq.next) printf("module %d piece %d: predicted %c, got %c (d16 %04x vs %04x)\n", mod, i, PNAME[pred], PNAME[nq.next], pl.T.d16(nf, clear), d);
      while ((int64_t)t.frame < nf) t.step(0);
      f = nf; q = nq;
      if (i < 9 && !(q == s[i + 1].q && f == s[i + 1].f)) { printf("module %d piece %d: plan broken\n", mod, i); return 1; }
    }
    mod++; if (cells(t)) { printf("module %d: field not empty (%d cells)\n", mod, cells(t)); return 1; }
    if (mod % 5 == 0) { printf("module %d frame %ld lines %04x score %06x level %d\n", mod, (long)f, t.lines(), t.score(), t.rd(H_LEVEL)); fflush(stdout); }
  }
  printf("level 20 at frame %ld, lines %04x, score %06x, queue %c%c%c, vram writes lost so far %u\n", (long)f, t.lines(), t.score(), PNAME[q.cur], PNAME[q.prev], PNAME[q.next], t.g.vram_drops);
  t.movie.resize(f); FILE *o = fopen(argv[2], "wb"); fwrite(t.movie.data(), 1, t.movie.size(), o); fclose(o);   // up to, not including, the new piece's first frame
}
