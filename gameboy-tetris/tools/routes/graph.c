// graph.c - which start-up divider values can be brought to the one state from which the movie works, by waiting and resetting?
//
// A node of the graph is (phase of the input clock relative to Y, divider at Y); everything else in the state is the same after
// every reset (checked for every edge). An edge is a wait of n frames, then one frame of the reset press; it leads to the next Y,
// dt M-cycles later. Search backwards from the movie's own node, by total time.
//   usage: graph ROM MOVIE OUT.txt NMAX THREADS PENALTY MAXFIRST
#include "starts.h"
#include <pthread.h>
static GB node_at(int phi){ GB g; start(&g, 1, 0, 0, 0); if (!to_Y(&g, 1e9)) exit(1); gb_run_until(&g, g.t + 4ull*(phi + KZ*F)); return g; }
static int N; static int *Row[F]; static long Bad[F], Fail[F], Snd[F];
static void row(int phi){
  int *dt = malloc(sizeof(int)*(N+1)); GB w = node_at(phi), g, y; start(&y, 1, 0, 0, 0); to_Y(&y, 1e9); uint64_t tY = y.t;
  for (int n = 0; n <= N; n++) { dt[n] = -1; if (n < KZ) continue; uint64_t b = tY + 4ull*(phi + (uint64_t)n*F); gb_run_until(&w, b);
    if (w.div_reads) { fprintf(stderr, "divider read while waiting, n=%d\n", n); exit(1); }
    g = w; gb_set_joy(&g, PRESS); gb_run_until(&g, b + 4ull*F); gb_set_joy(&g, 0);
    if (!to_Y(&g, b + 16ull*F)) { Fail[phi]++; continue; } int d = (g.t - tY)/4, phi2 = ((phi - d) % F + F) % F;
    gb_run_until(&g, g.t + 4ull*(phi2 + KZ*F)); if (g.div_reads) { Fail[phi]++; continue; }
    GB z = node_at(phi2); Diff q = differ(&z, &g); if (q.other) { Bad[phi]++; continue; } if (q.seen) Snd[phi]++; dt[n] = d; }
  Row[phi] = dt; }
static int todo[F], ntodo, next_; static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static void *work(void *u){ (void)u; for (;;) { pthread_mutex_lock(&mu); int i = next_++; pthread_mutex_unlock(&mu); if (i >= ntodo) return 0; row(todo[i]); } }
static void rows(int T){ pthread_t th[64]; next_ = 0; for (int i = 0; i < T; i++) pthread_create(th + i, 0, work, 0); for (int i = 0; i < T; i++) pthread_join(th[i], 0); }
static int zone(int c){ return (c >= 6535 && c <= 6542) || (c >= 2793 && c <= 2800) || (c >= 4347 && c <= 4354); }
typedef struct { int T, n, phi2, D2; } Best; static Best *V[3][F];                    // V[k][phi][D]: best way with exactly k resets
// graph rows ROM MOVIE NMAX THREADS PHI...   prints "phi n dt" for the given phases
static int rows_main(int c, char **v){ load(v[2], v[3]); N = atoi(v[4]); for (int i = 6; i < c; i++) todo[ntodo++] = atoi(v[i]); rows(atoi(v[5]));
  for (int i = 0; i < ntodo; i++) for (int n = KZ; n <= N; n++) if (Row[todo[i]][n] >= 0) printf("%d %d %d\n", todo[i], n, Row[todo[i]][n]); return 0; }
int main(int c, char **v){ if (c > 6 && !strcmp(v[1], "rows")) return rows_main(c, v); if (c < 8) return 2;
  load(v[1], v[2]); N = atoi(v[4]); int T = atoi(v[5]), pen = atoi(v[6]), K = atoi(v[7]);
  GB m; gb_reset(&m, rom); to_Y(&m, 1e9); int TY = m.t/4, phiF = ((-TY) % F + F) % F, DF = divM(&m);
  printf("target: phase %d, divider %d\n", phiF, DF); fflush(stdout);
  V[0][phiF] = malloc(NDIV * sizeof(Best)); for (int i = 0; i < NDIV; i++) V[0][phiF][i].T = 1 << 29; V[0][phiF][DF].T = 0;
  for (int k = 1; k <= 2; k++) { ntodo = 0; static uint8_t need[F]; memset(need, 0, sizeof need);
    for (int p = 0; p < F; p++) if (V[k-1][p]) for (int z = 0; z < F; z++) if (zone(z)) need[(p + z) % F] = 1;
    for (int p = 0; p < F; p++) if (need[p] && !Row[p]) todo[ntodo++] = p; rows(T);
    long b = 0, f = 0, s = 0, e = 0; for (int p = 0; p < F; p++) if (Row[p]) { b += Bad[p]; f += Fail[p]; s += Snd[p]; for (int n = 0; n <= N; n++) e += Row[p][n] >= 0; }
    int got = 0; static uint8_t cov[NDIV]; memset(cov, 0, sizeof cov); int np = 0;
    for (int p = 0; p < F; p++) if (need[p]) { np++; Best *w = V[k][p] = malloc(NDIV * sizeof *w); for (int i = 0; i < NDIV; i++) w[i].T = 1 << 29;
      for (int n = KZ; n <= N; n++) { int d = Row[p][n]; if (d < 0) continue; int p2 = ((p - d) % F + F) % F; Best *x = V[k-1][p2]; if (!x) continue;
        for (int D2 = 0; D2 < NDIV; D2++) if (x[D2].T < 1 << 29) { int D = ((D2 - d) % NDIV + NDIV) % NDIV, t = x[D2].T + d + pen; if (t < w[D].T) w[D] = (Best){t, n, p2, D2}; } }
      for (int i = 0; i < NDIV; i++) if (w[i].T < 1 << 29) cov[i] = 1; }
    for (int i = 0; i < NDIV; i++) got += cov[i];
    printf("%d resets: %d phases, %ld edges so far (reset did not happen %ld, state not equal %ld, readable sound register differs %ld); divider values reached: %d of %d\n", k, np, e, f, b, s, got, NDIV); fflush(stdout); }
  static int cur[NDIV], who[NDIV]; for (int i = 0; i < NDIV; i++) cur[i] = 1 << 29, who[i] = -1;
  for (int k = 0; k < K; k++) { int bp = -1; double bs = 1e30; for (int p = 0; p < F; p++) if (V[2][p]) { double s = 0; for (int i = 0; i < NDIV; i++) { double x = V[2][p][i].T < cur[i] ? V[2][p][i].T : cur[i]; s += x*x/1e10; } if (s < bs) bs = s, bp = p; }
    int miss = 0, mx = 0; double sum = 0; for (int i = 0; i < NDIV; i++) { if (V[2][bp][i].T < cur[i]) cur[i] = V[2][bp][i].T, who[i] = bp; if (cur[i] == 1 << 29) miss++; else { if (cur[i] > mx) mx = cur[i]; sum += cur[i]; } }
    printf("%d first phases (+%d): %d values without a way, longest %.1f s, mean %.1f s\n", k + 1, bp, miss, mx/1048576., sum/(NDIV - miss)/1048576.); fflush(stdout); }
  { FILE *t = fopen("build/routes/target.txt", "w"); fprintf(t, "%d %d %d\n", phiF, DF, TY); fclose(t); t = fopen("build/routes/rows.txt", "w"); for (int p = 0; p < F; p++) if (Row[p]) for (int n = KZ; n <= N; n++) if (Row[p][n] >= 0) fprintf(t, "%d %d %d\n", p, n, Row[p][n]); fclose(t); }
  FILE *o = fopen(v[3], "w"); int miss = 0; for (int i = 0; i < NDIV; i++) if (who[i] < 0) miss++; else { Best *x = &V[2][who[i]][i], *y = &V[1][x->phi2][x->D2]; fprintf(o, "%d %d %d %d\n", i, who[i], x->n, y->n); } fclose(o); return miss != 0; }
