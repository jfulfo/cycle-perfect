// verify.c - independent replay of a GBFM movie. Knows nothing about Tetris or the
// planner: it runs the prefix from power-on, stores the complete canonical machine state,
// then runs the loop N times and compares every byte of state after every pass.
#include "gb.h"
#include <stdio.h>
#include <stdlib.h>
static uint8_t *slurp(const char *p, size_t *n){
  FILE *f = fopen(p, "rb"); if (!f) { perror(p); exit(2); } fseek(f, 0, SEEK_END); *n = ftell(f); rewind(f);
  uint8_t *b = malloc(*n + 1); if (fread(b, 1, *n, f) != *n) exit(2); fclose(f); return b;
}
static uint64_t le(const uint8_t *p, int n){ uint64_t v = 0; while (n--) v = v << 8 | p[n]; return v; }
int main(int argc, char **argv){
  if (argc < 3) { fprintf(stderr, "usage: verify ROM MOVIE.gbfm [passes] [ramfill|r] [div16 hex] [clocks to line 0]\n"); return 2; }
  size_t rn, mn; uint8_t *rom = slurp(argv[1], &rn), *m = slurp(argv[2], &mn); int passes = argc > 3 ? atoi(argv[3]) : 5;
  if (rn != 32768 || mn < 32 || memcmp(m, "GBFM", 4) || m[4] != 1) { printf("bad ROM or movie header\n"); return 1; }
  uint32_t W = le(m+6, 2), P = le(m+8, 4), L = le(m+12, 4); const uint8_t *watch = m + 32, *in = watch + 36u*W;
  if (mn != 32 + 36ull*W + P + L || !L) { printf("bad movie length\n"); return 1; }
  if (le(m+16, 8) != fnv1a(rom, rn)) { printf("movie is for a different ROM\n"); return 1; }
  for (uint32_t i = 0; i < P + L; i++) if ((in[i] & 3) == 3 || (in[i] & 12) == 12) { printf("impossible d-pad input at frame %u\n", i); return 1; }
  static GB g; if (argc > 5) gb_handoff_div = strtol(argv[5], 0, 16); if (argc > 6) gb_handoff_line0 = atoi(argv[6]);
  gb_reset(&g, rom);
  if (argc > 4) { srand(12345); int r = argv[4][0] == 'r', v = strtol(argv[4], 0, 0);
    for (size_t i = 0; i < sizeof g.wram; i++) g.wram[i] = r ? rand() : v; for (size_t i = 0; i < sizeof g.hram; i++) g.hram[i] = r ? rand() : v;
    for (size_t i = 0; i < sizeof g.oam; i++) g.oam[i] = r ? rand() : v; }
  for (uint32_t i = 0; i < P; i++) gb_movie_frame(&g, i, in[i]);
  static uint8_t A[0x5000], B[0x5000]; size_t na = gb_canon(&g, A, 3), nv = gb_canon(&g, B, 1); (void)nv;
  printf("prefix %u frames, loop %u frames, state size %zu bytes\nstate after prefix: full %016lx, cpu-visible part %016lx\n", P, L, na, fnv1a(A, na), gb_hash(&g, 1));
  int bad = 0; uint8_t *reach = calloc(W + 1, 1);
  for (int k = 0; k < passes; k++) {
    uint64_t base = P + (uint64_t)k * L;
    for (uint32_t i = 0; i < L; i++) {
      gb_set_joy(&g, in[P + i]); uint64_t end = (base + i + 1) * (uint64_t)CLK_FRAME;
      while (g.t < end) {
        if (k == 0) for (uint32_t w = 0; w < W; w++) { const uint8_t *e = watch + 36u*w; uint8_t v = gb_peek(&g, le(e, 2)); int hit = e[4 + v/8] >> v%8 & 1;
          if (e[2] == 0 && !hit) { if (!bad++) printf("ALWAYS watch %u broken at loop frame %u: [%04lx]=%02x\n", w, i, le(e, 2), v); }
          if (e[2] == 1 && hit) reach[w] = 1; }
        gb_step(&g);
      }
    }
    size_t nb = gb_canon(&g, B, 3); int d = 0; for (size_t i = 0; i < na; i++) if (A[i] != B[i]) { if (d++ < 8) { size_t r; const char *nm = gb_canon_name(i, &r); printf("  differs: %s+0x%zx %02x -> %02x\n", nm, r, A[i], B[i]); } }
    printf("pass %d: frame %lu, full state %016lx, %d bytes differ\n", k + 1, (unsigned long)(base + L), fnv1a(B, nb), d); if (d || nb != na) bad++;
  }
  for (uint32_t w = 0; w < W; w++) if (watch[36u*w + 2] == 1 && !reach[w]) { printf("REACH watch %u never hit\n", w); bad++; }
  printf("VRAM writes lost to the PPU: %u\n%s\n", g.vram_drops, bad ? "NOT A LOOP" : "LOOP VERIFIED: the complete machine state repeats");
  return bad != 0;
}
