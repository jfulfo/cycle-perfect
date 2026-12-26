// logic.h - LOGIC-LEVEL MODEL of A-type Tetris, used for planning only.
// Its output is a prediction; every movie is checked on the emulator core.
// Piece geometry is decoded from the user's ROM at run time (none is stored here).
#pragma once
#include "tet.h"
#include <algorithm>
#include <array>
#include <cstring>
#include <map>
#include <unordered_map>

static const char PNAME[] = "LJIOSZT";
struct Cell { int8_t r, c; };
struct Geometry { Cell cell[28][4]; };   // absolute row / column (0..9) at the spawn position

static inline Geometry decode_geometry(const uint8_t *rom) {
  Geometry G; auto w = [&](int a) { return rom[a] | rom[a + 1] << 8; };
  const int list = 0x2B64;
  for (int s = 0; s < 28; s++) {
    int e = w(list + 2 * s), a = w(e); int8_t oy = rom[e + 2], ox = rom[e + 3];
    int m = w(a); int n = 0; a += 2;                        // a: tile stream, m: (y,x) stream
    for (; rom[a] != 0xFF; a++) {
      if (rom[a] == 0xFD) continue;                          // flip prefix
      if (rom[a] != 0xFE) {   // the game adds with carry, so a wrapping first sum adds 1
        int y = uint8_t(0x18 + uint8_t(oy) + (0x18 + uint8_t(oy) > 255) + rom[m]), x = uint8_t(0x3F + uint8_t(ox) + (0x3F + uint8_t(ox) > 255) + rom[m + 1]);
        if (n < 4)
          G.cell[s][n] = { int8_t((y - 16) >> 3), int8_t(((x - 8) >> 3) - 2) };
        n++; }
      m += 2;
    }
    if (n != 4) { fprintf(stderr, "geometry decode failed for sprite %d (%d cells)\n", s, n); exit(2); }
  }
  return G;
}

// ---- randomizer: result and duration are functions of the first DIV read
static inline uint32_t rng_cost(uint32_t n) { return 25 + 14 * n - n / 7; }   // M-cycles between successive DIV reads
static inline int rng_piece(uint16_t d16, int cur, int prev) {                // pieces 0..6; cur = new current, prev = new preview
  for (int tries = 3;; ) {
    uint32_t n = uint8_t((d16 >> 8) - 1); int x = n % 7;
    if (--tries == 0) return x;
    if (((x * 4 | cur * 4 | prev * 4) & 0xFC) != cur * 4) return x;
    d16 += 4 * rng_cost(n);
  }
}

// ---- input reachability for one piece over an empty upper field
enum { N_IN = 10 };
static const uint8_t IN[N_IN] = { 0, J_LEFT, J_RIGHT, J_A, J_B, J_DOWN, J_LEFT | J_A, J_LEFT | J_B, J_RIGHT | J_A, J_RIGHT | J_B };
static const uint8_t INCOST[N_IN] = { 0, 2, 2, 2, 2, 2, 3, 3, 3, 3 };
enum { TMAX = 200, SAFE_DROPS = 9 };   // no sideways moves or turns once this many rows down

struct Drop {                           // all ways to land one piece kind at one gravity setting
  struct Node { uint32_t st; int32_t parent; uint8_t in; uint16_t cost; };
  std::vector<std::vector<Node>> layer;                       // layer[t]: states before frame t
  // land[o][dx+6][r] : for landing frame L -> index into layer[L] and final input
  struct Land { int16_t L; uint8_t in; int32_t node; uint16_t cost; };
  std::vector<Land> land[4][14][18];
  int fpd;
  static uint32_t enc(int dx, int o, int y, int D, int T2, int C7, int held) { return (dx + 6) | o << 4 | y << 6 | D << 11 | T2 << 17 | C7 << 19 | held << 20; }

  void build(const Geometry &G, int piece, int fpd_, int tmax) {
    fpd = fpd_; layer.assign(tmax + 1, {});
    auto coll = [&](int o, int dx) { for (auto &c : G.cell[piece * 4 + o]) if (c.c + dx < 0 || c.c + dx > 9) return true; return false; };
    layer[0].push_back({ enc(0, 0, 0, fpd, 0, 1, 0), -1, 0, 0 });
    for (int t = 0; t < tmax; t++) {
      std::unordered_map<uint32_t, int> idx; auto &nx = layer[t + 1];
      for (int i = 0; i < (int)layer[t].size(); i++) {
        Node nd = layer[t][i]; uint32_t s = nd.st;
        int dx0 = int(s & 15) - 6, o0 = s >> 4 & 3, y0 = s >> 6 & 31, D0 = s >> 11 & 63, T0 = s >> 17 & 3, C0 = s >> 19 & 1, h0 = s >> 20;
        for (int k = 0; k < N_IN; k++) {
          uint8_t j = IN[k], pr = j & ~IN[h0]; int dx = dx0, o = o0, y = y0, D = D0, T2 = T0, C7 = C0;
          uint8_t mv = j & (J_LEFT | J_RIGHT | J_A | J_B);
          if (mv && (y >= SAFE_DROPS || (pr & mv) != mv)) continue;   // only fresh taps, only up high
          if (pr & J_B) { int q = (o + 1) & 3; if (coll(q, dx)) continue; o = q; }
          else if (pr & J_A) { int q = (o + 3) & 3; if (coll(q, dx)) continue; o = q; }
          if (pr & J_RIGHT) { if (coll(o, dx + 1)) continue; dx++; }
          if (pr & J_LEFT) { if (coll(o, dx - 1)) continue; dx--; }
          bool drop = false, cancel = true;
          if (j == J_DOWN && (!C7 || (pr & J_DOWN))) { C7 = 0; cancel = false; if (!T2) { T2 = 3; drop = true; } }
          if (cancel) { if (D) D--; else { D = fpd; drop = true; } }
          uint16_t cost = nd.cost + INCOST[k] + (j == J_DOWN && !(pr & J_DOWN) ? -1 : 0);
          if (drop) {
            if (y < 18) {   // this attempt lands if the piece rests after y drops
              auto &v = land[o][dx + 6][y];
              if (!v.empty() && v.back().L == t) { if (cost < v.back().cost) v.back() = { int16_t(t), uint8_t(k), i, cost }; }
              else v.push_back({ int16_t(t), uint8_t(k), i, cost });
            }
            y++; if (y > 17) continue;
          }
          if (T2) T2--;
          uint32_t e = enc(dx, o, y, D, T2, C7, k);
          auto it = idx.find(e);
          if (it == idx.end()) { idx[e] = nx.size(); nx.push_back({ e, i, uint8_t(k), cost }); }
          else if (nx[it->second].cost > cost) nx[it->second] = { e, i, uint8_t(k), cost };
        }
      }
    }
  }
  std::vector<uint8_t> inputs(const Land &l) const {
    std::vector<uint8_t> v(l.L + 1); v[l.L] = IN[l.in]; int i = l.node;
    for (int t = l.L; t > 0; t--) { v[t - 1] = IN[layer[t][i].in]; i = layer[t][i].parent; }
    return v;
  }
};

// ---- height profiles 0..4 per column, 3 bits each
typedef uint32_t Prof;
static inline int ph(Prof p, int c) { return p >> (3 * c) & 7; }
struct Place { uint8_t piece, o; int8_t dx; uint8_t r; Prof to; };   // r = successful drops before landing
struct Profiles {
  std::unordered_map<Prof, std::vector<Place>> next[7];
  std::unordered_map<Prof, int> good;       // profiles from which a perfect-clear Tetris is still possible
  // Can sprite s, moved dx, rest on p without holes and without rising above 4 rows?
  static bool fit(const Geometry &G, int s, int dx, Prof p, int &r, Prof &to) {
    int lo[10], hi[10]; for (int c = 0; c < 10; c++) { lo[c] = 99; hi[c] = -1; }
    for (auto &c : G.cell[s]) { int x = c.c + dx; if (x < 0 || x > 9) return false; int up = 17 - c.r; lo[x] = std::min(lo[x], up); hi[x] = std::max(hi[x], up); }
    r = 99; for (int x = 0; x < 10; x++) if (hi[x] >= 0) r = std::min(r, lo[x] - ph(p, x));
    to = p; for (int x = 0; x < 10; x++) if (hi[x] >= 0) { if (lo[x] - r != ph(p, x)) return false; int h = hi[x] - r + 1; if (h > 4) return false; to = (to & ~(7u << 3 * x)) | h << 3 * x; }
    return true;
  }
  void build(const Geometry &G) {
    std::vector<Prof> fr{ 0 }; std::vector<std::vector<Prof>> layers{ fr };
    std::unordered_map<Prof, int> seen{ { 0, 0 } };
    for (int d = 0; d < 9; d++) {
      std::vector<Prof> nx;
      for (Prof p : layers[d]) for (int pc = 0; pc < 7; pc++) { std::vector<Place> v;
        for (int o = 0; o < 4; o++) for (int dx = -6; dx <= 7; dx++) { int r; Prof to; if (!fit(G, pc * 4 + o, dx, p, r, to)) continue;
          // a full row before the end would clear it: forbid until the last piece
          bool full = true; for (int c = 0; c < 10; c++) if (!ph(to, c)) full = false;
          if (full) continue;
          v.push_back({ uint8_t(pc), uint8_t(o), int8_t(dx), uint8_t(r), to }); if (!seen.count(to)) { seen[to] = d + 1; nx.push_back(to); } }
        if (!v.empty()) next[pc][p] = v; }
      layers.push_back(nx);
    }
    Prof all = 0; for (int c = 0; c < 10; c++) all |= 4u << 3 * c;
    for (Prof p : layers[9]) { std::vector<Place> v;   // the finishing I
      for (int o = 0; o < 4; o++) for (int dx = -6; dx <= 7; dx++) { int r; Prof to; if (fit(G, 2 * 4 + o, dx, p, r, to) && to == all) v.push_back({ 2, uint8_t(o), int8_t(dx), uint8_t(r), 0 }); }
      if (!v.empty()) { next[2][p] = v; good[p] = 1; } }
    for (int d = 8; d >= 0; d--) for (Prof p : layers[d]) for (int pc = 0; pc < 7; pc++) { auto it = next[pc].find(p); if (it == next[pc].end()) continue;
        auto &v = it->second; v.erase(std::remove_if(v.begin(), v.end(), [&](const Place &q) { return !good.count(q.to); }), v.end());
        if (!v.empty()) good[p] = 1; }
    printf("profiles: %zu reachable, %zu on a path to a perfect-clear Tetris\n", seen.size(), good.size());
  }
};
