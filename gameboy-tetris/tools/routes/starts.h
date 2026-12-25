// starts.h - start-up states and the common tools for them.
// All times in M-cycles (4 clocks). A frame of input is F M-cycles.
#pragma once
#include "gb.h"
#include <stdio.h>
#include <stdlib.h>
#define F 17556
#define NDIV 16384
#define PRESS 0xF0            // A + B + Select + Start: the game's own reset
#define KZ 11                 // a "node" is the KZ-th input boundary after the LCD goes off in Init
#define YPC 0x23d             // PC just after Init has switched the LCD off
void gb_idle_tick(GB *g);
static uint8_t rom[32768], *movie_in; static uint32_t mvP, mvL;
static uint8_t *slurp(const char *p, size_t *n){ FILE *f = fopen(p, "rb"); if (!f) { perror(p); exit(2); } fseek(f, 0, SEEK_END); *n = ftell(f); rewind(f);
  uint8_t *b = malloc(*n + 1); if (fread(b, 1, *n, f) != *n) exit(2); fclose(f); return b; }
static uint32_t le32(const uint8_t *p){ return p[0] | p[1] << 8 | p[2] << 16 | (uint32_t)p[3] << 24; }
static void load(const char *r, const char *m){ size_t n; uint8_t *b = slurp(r, &n); if (n != 32768) exit(2); memcpy(rom, b, n);
  if (m) { b = slurp(m, &n); mvP = le32(b+8); mvL = le32(b+12); movie_in = b + 32 + 36*(b[6] | b[7] << 8); if (n != (size_t)(movie_in - b) + mvP + mvL) exit(2); } }
// registers at hand-off, mooneye boot_regs-dmg0, -dmgABC, -mgb:            B     C     D     E     H     L     F     A
static const uint8_t REGS[3][8] = { {0xFF,0x13,0x00,0xC1,0x84,0x03,0x00,0x01}, {0x00,0x13,0x00,0xD8,0x01,0x4D,0xB0,0x01}, {0x00,0x13,0x00,0xD8,0x01,0x4D,0xB0,0xFF} };
static const char *MODEL[3] = { "DMG-0", "DMG-A/B/C", "MGB" };
static uint32_t rs = 1; static uint8_t rnd(void){ rs ^= rs << 13; rs ^= rs >> 17; rs ^= rs << 5; return rs >> 11; }
// div: M-cycle part of the divider at hand-off (0..16383; the usual DMG has ABC8/4); pos: M-cycles the picture is ahead of the usual DMG
static void start(GB *g, int model, int div, int pos, uint32_t seed){
  gb_reset(g, rom); for (int i = 0; i < pos; i++) gb_idle_tick(g);
  g->iff = 1; memcpy(g->r, REGS[model], 8);
  uint64_t t = g->t; g->t = 0; g->next_ev = 0; g->ppu_ev -= t; g->line_t0 -= t; g->apu_sync = 0;   // hand-off is time 0
  g->div_off = (uint16_t)(4*div); g->fs = (g->div_off >> 13) & 7; g->apu_ev = 8192 - (g->div_off & 8191);
  if (seed) { rs = seed; for (size_t i = 0; i < sizeof g->wram; i++) g->wram[i] = rnd(); for (size_t i = 0; i < sizeof g->hram; i++) g->hram[i] = rnd();
    for (size_t i = 0; i < sizeof g->oam; i++) g->oam[i] = rnd(); for (size_t i = 0; i < sizeof g->vram; i++) g->vram[i] = rnd(); }
}
static int divM(const GB *g){ return gb_div16(g) >> 2; }
// run until Init has just switched the LCD off; 0 if that does not happen before clock lim
static int to_Y(GB *g, uint64_t lim){ while (g->t < lim) { uint8_t o = g->lcdc & 0x80; gb_step(g); if (o && !(g->lcdc & 0x80) && g->pc == YPC) return 1; } return 0; }
// Number of differing bytes between two states, not counting the divider and what is a function of it (sound sequencer).
// other: everything but sound; seen: sound state a program could read; hidden: sound state no program can read
typedef struct { int other, seen, hidden; char what[200]; } Diff;
static Diff differ(const GB *x, const GB *y){
  static __thread uint8_t A[0x5000], B[0x5000]; static __thread GB q; Diff d = {0,0,0,""}; int l = 0;
  q = *y; q.div_off += gb_div16(x) - gb_div16(y); q.fs = x->fs; q.apu_ev = q.t + (x->apu_ev - x->t);
  size_t n1 = gb_canon(x, A, 1), n = gb_canon(x, A, 3); gb_canon(&q, B, 3);
  for (size_t i = 0; i < n; i++) if (A[i] != B[i]) { size_t r; const char *m = gb_canon_name(i, &r);
    if (i >= n1) d.hidden++; else if (!strncmp(m, "g->ar", 5) || !strncmp(m, "g->ch", 5) || !strcmp(m, "g->apu_on")) d.seen++;
    else { d.other++; if (l < 150) l += snprintf(d.what + l, sizeof d.what - l, " %s+%zx", m, r); } }
  return d;
}
