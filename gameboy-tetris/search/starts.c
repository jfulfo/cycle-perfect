// starts.c - exhaustive check of the start-up set, and end-to-end replays from sampled starts.
//   starts all ROM MOVIE                 every model x picture position: one canonical state, and the time to reach it
//   starts replay ROM MOVIE PLAN N SEED [LAPS]   N random starts (model, position, divider, RAM, VRAM) played from hand-off
//   starts one ROM MOVIE PLAN MODEL DIV16 POS LAPS     one start; SHIFT in the environment spoils the wait by that many frames
#include "starts.h"
static int plan[NDIV][3];
static int TYm, phiF, DF;
static void base(void){ GB m; gb_reset(&m, rom); if (!to_Y(&m, 1e9)) exit(1); TYm = m.t/4; phiF = ((-TYm) % F + F) % F; DF = divM(&m); }
// time from hand-off to Y for a start: depends on model and picture position only
static int timeY(int model, int pos, uint32_t seed){ GB g; start(&g, model, 0, pos, seed); return to_Y(&g, 8ull*4*F) ? (int)(g.t/4) : -1; }
typedef struct { int first, delay, frames, end; } Out;
// plays start (model, div, pos) by the plan; compares the whole state with the movie's own state; then plays the movie from there
static int play(int model, int div, int pos, uint32_t seed, int laps, int shift, int verbose){
  int tY = timeY(model, pos, seed), D = (div + tY) % NDIV; int phi0 = plan[D][0], n1 = plan[D][1] + shift, n2 = plan[D][2];
  GB g; start(&g, model, div, pos, seed);
  int delay = (tY + phi0) % F;                                      // the first input byte is taken here, then one every F
  uint64_t b = 4ull*delay; gb_run_until(&g, b); int Y0 = (tY + phi0 - delay)/F;   // input boundary number of "boundary 0 after Y"
  #define IN(j) do{ gb_set_joy(&g, j); b += 4ull*F; gb_run_until(&g, b); }while(0)
  long k = 0; for (; k < Y0 + n1; k++) IN(0); IN(PRESS); k++;
  uint64_t y0 = 4ull*tY, lim = b + 16ull*F; int dt1;                // find the next Y while playing zeros
  { GB h = g; gb_set_joy(&h, 0); if (!to_Y(&h, lim)) return 0; dt1 = (h.t - y0)/4; y0 = h.t; } int phi1 = ((phi0 - dt1) % F + F) % F;
  long k1 = (long)((y0/4 + phi1 - delay)/F); for (; k < k1 + n2; k++) IN(0); IN(PRESS); k++;
  { GB h = g; gb_set_joy(&h, 0); if (!to_Y(&h, b + 16ull*F)) return 0; y0 = h.t; }
  int fm = (TYm + phiF)/F + KZ;                                     // movie frame at which we join it
  if ((y0/4 + phiF - delay) % F) { if (verbose) puts("  input phase wrong"); return 0; }
  long k2 = (long)((y0/4 + phiF - delay)/F); for (; k < k2 + KZ; k++) IN(0);
  GB m; gb_reset(&m, rom); for (int i = 0; i < fm; i++) gb_movie_frame(&m, i, movie_in[i]);
  Diff q = differ(&m, &g); int same = !q.other && gb_div16(&m) == gb_div16(&g);
  if (verbose) printf("  %s, divider %04X, picture +%d, RAM seed %u: first input after %d M-cycles, resets at inputs %d and %ld, joins the movie's frame %d after %.2f s: %s (sound differs in %d+%d bytes)%s\n", MODEL[model], 4*div, pos, seed, delay,
     Y0 + n1, k1 + n2, fm, g.t/4194304., same ? "SAME STATE" : "different", q.seen, q.hidden, q.what);
  if (!same && !shift) return 0;
  if (laps) { static __thread GB S; for (uint32_t i = fm; i < mvP; i++) { IN(movie_in[i]); if (gb_peek(&g, 0xFFE1) == 1 || gb_peek(&g, 0xFFE1) == 4) { printf("  game over at movie frame %u\n", i); return 0; } }
    S = g; for (int l = 1; l <= laps; l++) { for (uint32_t i = 0; i < mvL; i++) IN(movie_in[mvP + i]); Diff d = differ(&S, &g);
      printf("  lap %d: %d bytes differ outside sound, sound %d+%d, divider %s, score %02x%02x%02x lines %02x%02x state %02x\n", l, d.other, d.seen, d.hidden, gb_div16(&S) == gb_div16(&g) ? "same" : "different",
        gb_peek(&g,0xC0A2), gb_peek(&g,0xC0A1), gb_peek(&g,0xC0A0), gb_peek(&g,0xFF9F), gb_peek(&g,0xFF9E), gb_peek(&g,0xFFE1)); if (d.other || gb_div16(&S) != gb_div16(&g)) return 0; } }
  return 1; }
static void load_plan(const char *p){ FILE *f = fopen(p, "r"); int d, a, b, c, n = 0; if (!f) exit(2); while (fscanf(f, "%d %d %d %d", &d, &a, &b, &c) == 4) { plan[d][0] = a; plan[d][1] = b; plan[d][2] = c; n++; } if (n != NDIV) { printf("plan has %d of %d divider values\n", n, NDIV); exit(1); } }
int main(int c, char **v){
  setvbuf(stdout, 0, _IOLBF, 0); load(v[2], v[3]); base();
  if (!strcmp(v[1], "all")) { GB z; start(&z, 1, 0, 0, 0); to_Y(&z, 1e9); gb_run_until(&z, z.t + 4ull*KZ*F); long bad = 0, snd = 0, n = 0; int lo = 1 << 30, hi = 0, m8[8] = {0}; static int hist[NDIV];
    for (int mo = 0; mo < 3; mo++) for (int p = 0; p < F; p++) { GB g; start(&g, mo, 0, p, 1 + mo*F + p); n++; if (!to_Y(&g, 32ull*F)) { bad++; continue; } int t = g.t/4; gb_run_until(&g, g.t + 4ull*KZ*F);
      if (g.div_reads) { printf("divider read\n"); return 1; } Diff q = differ(&z, &g); snd += q.seen != 0; if (q.other) { if (bad++ < 5) printf("%s +%d: %d %d %s\n", MODEL[mo], p, q.other, q.seen, q.what); } if (t < lo) lo = t; if (t > hi) hi = t; m8[t & 7]++; hist[t % NDIV]++; }
    printf("%ld starts (3 models x %d picture positions, every one with different random RAM and VRAM): %ld end in another state (in %ld a sound length or sweep counter left by the start-up beep differs).\nTime from hand-off to Y: %d to %d M-cycles; mod 8:", n, F, bad, snd, lo, hi); for (int i = 0; i < 8; i++) printf(" %d", m8[i]); puts(""); return bad != 0; }
  load_plan(v[4]);
  if (!strcmp(v[1], "one")) return !play(atoi(v[5]), strtol(v[6], 0, 16) >> 2, atoi(v[7]), 7, atoi(v[8]), getenv("SHIFT") ? atoi(getenv("SHIFT")) : 0, 1);
  int N = atoi(v[5]), ok = 0; uint32_t s = atoi(v[6]) * 2654435761u + 1; int laps = c > 7 ? atoi(v[7]) : 0;
  for (int i = 0; i < N; i++) { s = s*1664525u + 1013904223u; int mo = (s >> 8) % 3; s = s*1664525u + 1013904223u; int d = (s >> 8) % NDIV; s = s*1664525u + 1013904223u; int p = (s >> 8) % F; ok += play(mo, d, p, s | 1, laps, 0, laps || i < 5); }
  printf("%d of %d sampled starts reach the movie's state\n", ok, N); return ok != N; }
