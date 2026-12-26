// lap.cpp - from the warm-up movie (level 20, empty field) plan one lap of exactly
// 4,096 frames that returns to the same empty field and piece queue, then repeat it on
// the emulator core until the whole machine state repeats.
#include "plan.h"
#include <unistd.h>
static Queue queue_of(const Tet &t) { return { uint8_t(t.rd(A_ACTIVE + 3) >> 2), uint8_t(t.rd(A_PREVIEW + 3) >> 2), uint8_t(t.rd(H_NEXT2) >> 2) }; }
static int cells(const Tet &t) { int n = 0; for (int r = 0; r < 18; r++) for (int c = 0; c < 10; c++) n += t.rd(A_BOARD + 2 + r * 32 + c) != 0x2F; return n; }
static std::vector<uint8_t> slurp(const char *p) { std::vector<uint8_t> v; if (FILE *f = fopen(p, "rb")) { int c; while ((c = fgetc(f)) != EOF) v.push_back(c); fclose(f); } return v; }
static void spit(const char *p, const std::vector<uint8_t> &v) { std::string q = std::string(".tmp/new.") + std::to_string(getpid()); FILE *f = fopen(q.c_str(), "wb"); fwrite(v.data(), 1, v.size(), f); fclose(f); rename(q.c_str(), p); }
int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: lap ROM WARM MODULES LAP.out MOVIE.gbfm [K] [seed] [laps per loop]\n"); return 2; }
  if (!access(argv[5], F_OK)) { printf("%s exists; published movies are never overwritten\n", argv[5]); return 1; }
  auto rom = Tet::load(argv[1]); auto warm = slurp(argv[2]); int mods = atoi(argv[3]); size_t K = argc > 6 ? atol(argv[6]) : 20000; uint64_t seed = argc > 7 ? atol(argv[7]) : 1; int M = argc > 8 ? atoi(argv[8]) : 1;
  Tet t; gb_reset(&t.g, rom.data()); for (uint8_t j : warm) t.step(j);
  // `warm` ends just before the vblank that brings the new piece
  Tet p = t; p.step(0); p.step(0);
  Queue q = queue_of(p); int64_t f0 = t.frame; Planner pl; pl.init(rom.data()); if (getenv("MARGIN")) { pl.margin_lock = atoi(getenv("MARGIN")); pl.margin_clear = pl.margin_lock + 36; } pl.rng.seed(seed);
  pl.T.div0 = uint32_t(p.g.last_vblank_t % CLK_FRAME) + p.g.div_off;
  int fpd = p.rd(H_FPD); printf("lap start: movie frame %ld, level %d, frames per row setting %d, queue %c%c%c, field cells %d, lines %04x score %06x\n", (long)f0, p.rd(H_LEVEL), fpd, PNAME[q.cur], PNAME[q.prev], PNAME[q.next], cells(p), p.lines(), p.score());
  std::vector<uint8_t> lap = slurp(argv[4]);
  if (lap.size() != 4096) {
    std::vector<std::vector<Step>> all; auto s = pl.plan(q, f0, mods, fpd, K, f0 + 4096, q, 4096.0 / mods, 0.3, 0, true, &all);
    if (s.empty()) { printf("no lap found with K=%zu\n", K); return 1; }
    printf("%zu candidate laps\n", all.size()); size_t pick = 0, tried = 0;
    for (; pick < all.size() && tried < 400 / M; pick++, tried++) {   // want one that also brings the hidden waveform phases back
      auto m = pl.movie(all[pick], fpd, f0 + 4096); Tet u = t; ApuCh c[2][4]; bool ok = true; int first = 2, second = 2 + M;
      // Candidate TEST ONLY: poke the counters to their saturated values, because the digit
      // printing time shifts sound events by a few cycles. The real run below never pokes.
      for (int a = 0; a < 3; a++) u.g.wram[A_SCORE - 0xC000 + a] = 0x99;
      u.g.hram[H_LINES - 0xFF80] = u.g.hram[H_LINES + 1 - 0xFF80] = 0x99;
      for (int k = 0; k <= second && ok; k++) { for (uint8_t j : m) u.step(j); ok = !u.state(); static uint8_t scratch[0x5000]; gb_canon(&u.g, scratch, 3); Tet v = u; v.step(0); v.step(0); ok = ok && queue_of(v) == q && !cells(v);
        if (k == first || k == second) for (int i = 0; i < 4; i++) c[k == second][i] = gb_phase(&u.g, i); }
      if (!ok) { printf("candidate %zu: model and emulator disagree\n", pick); continue; }
      bool same = true; for (int i = 0; i < 4; i++) if (c[0][i].pos != c[1][i].pos || c[0][i].cnt != c[1][i].cnt || c[0][i].lfsr != c[1][i].lfsr) same = false;
      if (same) { printf("candidate %zu: waveform phases repeat as well\n", pick); break; }
    }
    if (pick >= all.size() || tried >= 400 / M) { printf("no candidate repeats the waveform phases; taking the first\n"); pick = 0; }
    s = all[pick]; lap = pl.movie(s, fpd, f0 + 4096); int presses = 0; uint8_t h = 0; for (uint8_t j : lap) { presses += __builtin_popcount(j & ~h); h = j; }
    printf("lap found: %zu pieces, %d button presses:", s.size(), presses); for (auto &a : s) printf(" %c", PNAME[a.q.cur]); printf("\n"); spit(argv[4], lap);
  }
  std::map<uint64_t, int> seen, seenv; int same = 0; bool vis = false; static uint8_t A[0x5000], B[0x5000]; size_t nb = 0; std::vector<uint8_t> mv = warm;
  for (int k = 1; k <= 330 + 9 * M; k++) {
    for (uint8_t j : lap) { t.step(j); if (t.state()) { printf("lap %d: game left play state at frame %lu\n", k, t.frame); return 1; } }
    mv.insert(mv.end(), lap.begin(), lap.end());
    Tet z = t; z.step(0); z.step(0); Queue zq = queue_of(z); if (!(zq == q) || cells(z)) { printf("lap %d: came back wrong: queue %c%c%c, %d cells\n", k, PNAME[zq.cur], PNAME[zq.prev], PNAME[zq.next], cells(z)); return 1; }
    uint64_t hv = gb_hash(&t.g, 1); size_t n = gb_canon(&t.g, B, 3); uint64_t h = fnv1a(B, n);
    if (!vis && seenv.count(hv)) { printf("everything the CPU can see repeats: lap %d equals lap %d\n", k, seenv[hv]); vis = true; } seenv.emplace(hv, k);
    bool hit = seen.count(h);
    if (k <= 3 || k % 50 == 0 || hit) printf("lap %d: frame %lu lines %04x score %06x state %016lx cpu-visible %016lx\n", k, t.frame, t.lines(), t.score(), h, hv);
    if (hit) { M = k - seen[h]; printf("FULL MACHINE STATE REPEATS: after lap %d it is what it was %d lap(s) earlier\n", k, M); same = k; break; }
    if (nb == n && M == 1 && k > 325) { int d = 0; for (size_t i = 0; i < n; i++) d += A[i] != B[i]; printf("lap %d: %d state bytes differ from one lap ago:", k, d); d = 0;
      for (size_t i = 0; i < n && d < 12; i++) if (A[i] != B[i]) { size_t r; const char *nm = gb_canon_name(i, &r); printf(" %s+%zx:%02x->%02x", nm, r, A[i], B[i]); d++; } printf("\n"); }
    memcpy(A, B, n); nb = n; seen[h] = k; fflush(stdout);
  }
  if (!same) return 1;
  // prefix = warm-up + (same-M) laps; loop = M laps
  size_t P = warm.size() + size_t(same - M) * 4096, W = 0; std::vector<uint8_t> o; auto p32 = [&](uint64_t v, int n) { for (int i = 0; i < n; i++) o.push_back(v >> 8 * i); };
  o.insert(o.end(), { 'G', 'B', 'F', 'M', 1, 0 });
  struct Watch { uint16_t a; uint8_t kind; std::vector<uint8_t> v; }; std::vector<Watch> ws = {
    { H_STATE, 0, { 0 } }, { H_PAUSED, 0, { 0 } },                                            // always in play, never paused
    { H_LINES, 0, { 0x99, 0x03 } }, { H_LINES + 1, 0, { 0x99, 0x00 } }, { H_LEVEL, 0, { 20 } },            // saturated: 9999+4 shows as 0003 for a few cycles, then the game writes 9999
    { H_LOCK, 1, { 3 } }, { H_WIPE, 1, { 10 } }, { H_FLASH, 1, { 6 } } };                       // pieces lock, rows clear
  W = ws.size(); p32(W, 2); p32(P, 4); p32(4096 * M, 4); p32(fnv1a(rom.data(), 32768), 8); p32(0, 8);
  for (auto &w : ws) { p32(w.a, 2); o.push_back(w.kind); o.push_back(0); uint8_t b[32] = {}; for (uint8_t v : w.v) b[v / 8] |= 1 << v % 8; o.insert(o.end(), b, b + 32); }
  o.insert(o.end(), mv.begin(), mv.begin() + P + 4096 * M); spit(argv[5], o);
  printf("wrote %s: prefix %zu frames, loop %d frames\n", argv[5], P, 4096 * M);
}
