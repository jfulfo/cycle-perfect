// sbany.c - stock SameBoy (its own boot ROM, nothing poked, only button inputs): wait and soft reset, then the movie.
//   sbany ROM MOVIE BOOT REFBOOT PLAN ROWS SEED LAPS [SHIFT]    times in M-cycles from the hand-off (PC = 0100)
// REFBOOT starts SameBoy at the documented DMG hand-off; that run only says which divider and which state the movie expects.
#include "Core/gb.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define F 17556
#define ND 16384
#define KZ 11
typedef GB_gameboy_t SB;
static uint32_t px[256*256]; static uint32_t rgb(SB *g, uint8_t r, uint8_t a, uint8_t b){ return r<<16|a<<8|b; } static void vb(SB *g, GB_vblank_type_t t){}
static uint8_t *slurp(const char *p, size_t *n){ FILE *f = fopen(p, "rb"); if (!f) { perror(p); exit(2); } fseek(f,0,SEEK_END); *n = ftell(f); rewind(f); uint8_t *b = malloc(*n+1); if (fread(b,1,*n,f) != *n) exit(2); fclose(f); return b; }
static uint32_t le(const uint8_t *p, int n){ uint32_t v = 0; while (n--) v = v<<8 | p[n]; return v; }
static uint8_t *rom; static size_t rn;
typedef struct { SB g; uint64_t t; uint8_t joy; uint64_t Y[64]; int dY[64], nY; } M;     // t in units of 1/8 M-cycle; Y: moments when the LCD goes off at PC 023D
static M X_, Z_; static int divp, lcdp;     // aided runs only: DIVPOKE, LCDPOKE in clocks (environment)
static void boot(M *m, const char *b, int seed){ GB_random_seed((uint64_t)seed*0x9E3779B97F4A7C15ull+1); for (int i=0;i<64;i++) GB_random();
  GB_init(&m->g, GB_MODEL_DMG_B); GB_set_pixels_output(&m->g, px); GB_set_rgb_encode_callback(&m->g, rgb); GB_set_vblank_callback(&m->g, vb); GB_set_emulate_joypad_bouncing(&m->g, false); GB_set_turbo_mode(&m->g, true, true); GB_set_rendering_disabled(&m->g, true);
  if (GB_load_boot_rom(&m->g, b)) exit(2); GB_load_rom_from_buffer(&m->g, rom, rn); while (!(m->g.boot_rom_finished && m->g.pc == 0x100)) GB_run(&m->g); 
  if (m == &X_ || m == &Z_) { if (divp) m->g.div_counter += divp; for (int i = 0; i < 2*lcdp; i += 8) GB_display_run(&m->g, 8, true); }
  m->t = 0; m->joy = 0; m->nY = 0; }
static void to(M *m, uint64_t mc){ while (m->t < 8*mc) { uint8_t o = m->g.io_registers[GB_IO_LCDC] & 0x80; m->t += GB_run(&m->g); if (o && !(m->g.io_registers[GB_IO_LCDC] & 0x80) && m->g.pc == 0x23d && m->nY < 64) { m->Y[m->nY] = m->t/8; m->dY[m->nY++] = m->g.div_counter >> 2; } } }
static void joy(M *m, uint8_t j){ if (j != m->joy) { GB_set_key_mask(&m->g, j); m->joy = j; } }
#define HR(a) (m->g.hram[(a)-0xFF80])
#define WR(a) (m->g.ram[(a)&0x1FFF])
static char what[400]; static int soundd; // CPU-visible differences outside the sound registers; those are counted in soundd
static int diff(M *x, M *y){ int d = 0, l = 0; soundd = 0; what[0] = 0; for (int i=0;i<0x2000;i++) d += (x->g.ram[i] != y->g.ram[i]) + (x->g.vram[i] != y->g.vram[i]); for (int i=0;i<0x7F;i++) d += x->g.hram[i] != y->g.hram[i];
  for (int i=0;i<0xA0;i++) d += x->g.oam[i] != y->g.oam[i]; d += memcmp(&x->g.registers, &y->g.registers, sizeof x->g.registers) != 0; d += x->g.ime != y->g.ime; for (int i=0;i<0x80;i++) if (i != 4 && GB_safe_read_memory(&x->g, 0xFF00+i) != GB_safe_read_memory(&y->g, 0xFF00+i)) { if (i >= 0x10 && i < 0x40) soundd++; else { d++; if (l < 300) l += sprintf(what+l, " FF%02X", i); } } return d; }
int main(int c, char **v){ setvbuf(stdout, 0, _IOLBF, 0); if (c < 9) return 2; size_t mn; rom = slurp(v[1], &rn); uint8_t *mv = slurp(v[2], &mn); uint32_t P = le(mv+8,4), L = le(mv+12,4); const uint8_t *in = mv + 32 + 36*le(mv+6,2); int seed = atoi(v[7]), laps = atoi(v[8]), shift = c > 9 ? atoi(v[9]) : 0;
  static int plan[ND][3]; FILE *f = fopen(v[5], "r"); int a, b, e, d; while (fscanf(f, "%d %d %d %d", &a, &b, &e, &d) == 4) plan[a][0] = b, plan[a][1] = e, plan[a][2] = d; fclose(f);
  static M R; if (getenv("DIVPOKE")) divp = atoi(getenv("DIVPOKE")); if (getenv("LCDPOKE")) lcdp = atoi(getenv("LCDPOKE")); if (divp || lcdp) printf("AIDED: divider %+d clocks, picture %+d clocks\n", divp, lcdp);
   M *m = &R; boot(m, v[4], 1); to(m, 13*F); int TR = R.Y[0], phiR = ((-TR) % F + F) % F, DR = R.dY[0]; printf("reference: LCD off after %d M-cycles, phase %d, divider %d\n", TR, phiR, DR);
  m = &X_; boot(m, v[3], seed); printf("stock hand-off: divider %04X, line %d, LY %d; RAM seed %d, first bytes %02X %02X %02X\n", X_.g.div_counter, X_.g.current_line, GB_safe_read_memory(&X_.g, 0xFF44), seed, X_.g.ram[0], X_.g.ram[1], X_.g.ram[2]);
  // time to the first LCD off is found by a separate run with no input
  boot(&Z_, v[3], seed); to(&Z_, 5*F); int T = Z_.Y[0], D = Z_.dY[0]; int *p = plan[(D - (DR - 12679) + ND) % ND]; int phi = p[0], n1 = p[1] + shift, n2 = p[2];
  int delay = (T + phi) % F; printf("LCD off after %d M-cycles, divider there %d; plan: phase %d, resets at boundaries %d and %d; first input byte after %d M-cycles, then one every %d\n", T, D, phi, n1, n2, delay, F);
  to(m, delay); uint64_t t = delay; long k = 0; int used = 0; uint64_t y = T;
  #define FR(j) do { joy(m, j); t += F; to(m, t); k++; } while (0)
  long n = (y + phi - delay)/F + n1; while (k < n) FR(0); FR(0xF0); for (int i = 0; i < 6 && X_.nY < 2; i++) FR(0); if (X_.nY < 2) { puts("first reset did not happen"); return 1; }
  y = X_.Y[1]; phi = ((delay - (long)y) % F + F) % F; printf("first reset: LCD off %ld M-cycles after the last time, phase now %d, divider %d\n", (long)(X_.Y[1]-X_.Y[0]), phi, X_.dY[1]);
  n = (y + phi - delay)/F + n2; while (k < n) FR(0); FR(0xF0); for (int i = 0; i < 6 && X_.nY < 3; i++) FR(0); if (X_.nY < 3) { puts("second reset did not happen"); return 1; } (void)used;
  y = X_.Y[2]; phi = ((delay - (long)y) % F + F) % F; int off = (X_.dY[2] - DR + ND + ND/2) % ND - ND/2; printf("second reset: LCD off %ld later, phase %d (movie: %d), divider %d (movie: %d, difference %d M-cycles)\n", (long)(X_.Y[2]-X_.Y[1]), phi, phiR, X_.dY[2], DR, off);
  n = (y + phi - delay)/F + KZ; while (k < n) FR(0); int df0 = diff(&R, &X_); printf("joins the movie at its frame 13 after %.2f s: %d CPU-visible bytes differ from the reference outside the sound registers, %d in them (divider: see above)%s\n", X_.t/8/1048576., df0, soundd, what); if (getenv("JOINONLY")) return !(df0 == 0 && off == 0 && phi == phiR);
  int over = 0, pause = 0; for (uint32_t i = 13; i < P && !over; i++) { FR(in[i]); if (HR(0xFFE1) == 1 && i > 200) { over = 1; printf("GAME OVER at movie frame %u\n", i); } }
  printf("after the lead-in: score %02X%02X%02X lines %02X%02X level %d state %02X\n", WR(0xC0A2), WR(0xC0A1), WR(0xC0A0), HR(0xFF9F), HR(0xFF9E), HR(0xFFA9), HR(0xFFE1)); if (over) return 1;
  static uint8_t A[0x2100]; for (int l = 1; l <= laps; l++) { memcpy(A, X_.g.ram, 0x2000); memcpy(A+0x2000, X_.g.hram, 0x7F); int dv = X_.g.div_counter, bad = 0, clears = 0; uint8_t last = HR(0xFF9C);
    for (uint32_t i = 0; i < L; i++) { FR(in[P+i]); if (HR(0xFFE1)) bad++; if (HR(0xFFAB)) pause++; if (HR(0xFF9C) != last) { last = HR(0xFF9C); clears += last == 6; } }
    int df = memcmp(A, X_.g.ram, 0x2000) || memcmp(A+0x2000, X_.g.hram, 0x7F); printf("lap %d: RAM %s, divider %s, frames not in play %d, paused %d, row clears %d\n", l, df ? "DIFFERENT" : "identical", dv == X_.g.div_counter ? "identical" : "different", bad, pause, clears); if (df || bad || pause) return 1; }
  puts("PASS"); return 0; }
