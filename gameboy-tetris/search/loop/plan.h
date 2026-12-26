// plan.h - beam search over piece placements and landing frames, on the logic model.
#pragma once
#include "logic.h"
#include <memory>
#include <random>

struct Timing {              // measured on the emulator, see play.cpp
  uint32_t div0 = 0;         // div16 at the vblank inside movie frame k = div0 + k*CLK_FRAME
  int off_lock = 464;        // clocks from vblank to the first DIV read, ordinary lock
  int off_clear = 1588;      // same, after a line clear
  int gap_lock = 3;          // new piece's first frame minus landing frame
  int gap_clear = 94;        // same when rows were cleared
  uint16_t d16(int64_t f, bool clear) const { return uint16_t(div0 + (uint32_t)((f & 4095) * CLK_FRAME) + (clear ? off_clear : off_lock)); }
};
struct Queue { uint8_t cur, prev, next; bool operator==(const Queue &o) const { return cur == o.cur && prev == o.prev && next == o.next; } };
struct Step { Place pl; Drop::Land land; int64_t f; Queue q; };   // f, q at this piece's spawn

struct Planner {
  Geometry G; Profiles P; Timing T; std::map<int, std::unique_ptr<Drop>> tab;   // key piece*100+fpd
  std::mt19937_64 rng{ 1 };
  int margin_lock = 12, margin_clear = 48;          // clocks of timing slack a piece draw must survive, each way
  void init(const uint8_t *rom) { G = decode_geometry(rom); P.build(G); init3(); }
  bool ok3[7][7][7] = {};                           // can these three pieces start a module?
  void init3() { for (int a = 0; a < 7; a++) for (int b = 0; b < 7; b++) for (int c = 0; c < 7; c++) {
    std::vector<Prof> S{ 0 }; for (int pc : { a, b, c }) { std::vector<Prof> N; for (Prof p : S) { auto it = P.next[pc].find(p); if (it != P.next[pc].end()) for (auto &q : it->second) N.push_back(q.to); } S = N; }
    ok3[a][b][c] = !S.empty(); } }
  const Drop &drop(int piece, int fpd) {
    auto &d = tab[piece * 100 + fpd];
    if (!d) { d = std::make_unique<Drop>(); d->build(G, piece, fpd, fpd <= 2 ? 64 : 90); }
    return *d;
  }
  int draw(int64_t f, bool clear, int cur, int prev) const {      // -1 when too close to a DIV tick to trust
    uint16_t d = T.d16(f, clear); int m = clear ? margin_clear : margin_lock, x = rng_piece(d, cur, prev);
    for (int e = -m; e <= m; e += 4) if (rng_piece(uint16_t(d + e), cur, prev) != x) return -1;
    return x;
  }
  struct Node { Prof p; Queue q; int64_t f; int32_t parent; const Place *pl; const Drop::Land *ld; int cost; double score; };
  // Plan `mods` perfect-clear Tetrises (10 pieces each) from an empty field.
  // If target>=0 the last spawn must be exactly at frame `target` with queue qt.
  // pace: wanted frames per module (0 = as fast as possible).
  std::vector<Step> plan(Queue q0, int64_t f0, int mods, int fpd, size_t K, int64_t target, Queue qt, double pace, double wcost, int first_zero, bool verbose = false, std::vector<std::vector<Step>> *all = nullptr) {
    std::vector<std::vector<Node>> L(1); L[0].push_back({ 0, q0, f0, -1, nullptr, nullptr, 0, 0 });
    int depth = mods * 10; std::uniform_real_distribution<double> U(0, 1);
    for (int d = 0; d < depth; d++) {
      std::unordered_map<uint64_t, int> idx; std::vector<Node> nx; bool last = d % 10 == 9;
      for (int i = 0; i < (int)L[d].size(); i++) {
        const Node n = L[d][i]; auto it = P.next[n.q.cur].find(n.p); if (it == P.next[n.q.cur].end()) continue;
        const Drop &D = drop(n.q.cur, fpd);
        for (const Place &pl : it->second) for (const auto &ld : D.land[pl.o][pl.dx + 6][pl.r]) {
          if (d == 0 && first_zero) { auto v = D.inputs(ld); bool z = true; for (int k = 0; k < first_zero; k++) z &= !v[k]; if (!z) continue; }
          int64_t f = n.f + ld.L + (last ? T.gap_clear : T.gap_lock);
          int x = draw(f, last, n.q.prev, n.q.next); if (x < 0) continue;
          Queue q{ n.q.prev, n.q.next, uint8_t(x) }; Prof p = last ? 0 : pl.to;
          if (P.next[q.cur].find(last ? 0 : p) == P.next[q.cur].end()) continue;      // next piece must have a move
          if (last && !ok3[q.cur][q.prev][q.next]) continue;
          if (d + 1 < depth && !last) { if (P.next[q.cur].find(p) == P.next[q.cur].end() || P.next[q.cur].find(p)->second.empty()) continue; }
          if (target >= 0 && ((d + 1 == depth - 2 && q.next != qt.cur) || (d + 1 == depth - 1 && q.next != qt.prev))) continue;
          if (d + 1 == depth && target >= 0 && (f != target || !(q == qt))) continue;
          int cost = n.cost + ld.cost; double want = f0 + pace * ((d + 1) / 10) + (pace - 91) * ((d + 1) % 10) / 10.0;   // the clear costs 91 extra frames at the end of each module
          double score = wcost * cost + (pace > 0 ? std::abs(f - want) * 0.5 : double(f)) + U(rng) * 6;
          uint64_t key = p * 1000003ull ^ (uint64_t)(q.cur * 49 + q.prev * 7 + q.next) << 50 ^ (uint64_t)f << 30;
          if (all && d + 1 == depth) key = key * 31 + i;
          auto jt = idx.find(key);
          if (jt == idx.end()) { idx[key] = nx.size(); nx.push_back({ p, q, f, i, &pl, &ld, cost, score }); }
          else if (nx[jt->second].cost > cost) nx[jt->second] = { p, q, f, i, &pl, &ld, cost, score };
        }
      }
      if (nx.size() > K) { std::nth_element(nx.begin(), nx.begin() + K, nx.end(), [](const Node &a, const Node &b) { return a.score < b.score; }); nx.resize(K); }
      if (verbose) { int64_t lo = 1ll << 60, hi = 0; for (auto &n : nx) { lo = std::min(lo, n.f); hi = std::max(hi, n.f); } printf("  piece %d: %zu nodes, frames +%ld..+%ld\n", d + 1, nx.size(), long(lo - f0), long(hi - f0)); fflush(stdout); }
      if (nx.empty()) return {};
      L.push_back(std::move(nx));
    }
    std::vector<int> ord(L[depth].size()); for (size_t i = 0; i < ord.size(); i++) ord[i] = i;
    std::sort(ord.begin(), ord.end(), [&](int a, int b) { return L[depth][a].score < L[depth][b].score; });
    auto trace = [&](int b) { std::vector<Step> out(depth);
      for (int d = depth; d > 0; d--) { const Node &n = L[d][b]; const Node &m = L[d - 1][n.parent]; out[d - 1] = { *n.pl, *n.ld, m.f, m.q }; b = n.parent; }
      return out; };
    if (all) for (int i : ord) all->push_back(trace(i));
    return trace(ord[0]);
  }
  // Movie bytes for a plan, from its first spawn frame up to (not including) `end`.
  std::vector<uint8_t> movie(const std::vector<Step> &s, int fpd, int64_t end) {
    std::vector<uint8_t> m(end - s[0].f, 0);
    for (auto &a : s) { auto v = drop(a.q.cur, fpd).inputs(a.land); std::copy(v.begin(), v.end(), m.begin() + (a.f - s[0].f)); }
    return m;
  }
};
