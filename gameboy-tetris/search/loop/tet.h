// tet.h - drive the real game (32 KB ROM, identified by SHA-1 in README/REPORT)
// on the core in gb.c, reading its RAM. Addresses are the public ones from
// kaspermeerts/tetris.
#pragma once
extern "C" {
#include "gb.h"
}
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

enum : uint16_t {
  A_SCORE = 0xC0A0, A_ACTIVE = 0xC200, A_PREVIEW = 0xC210, A_BOARD = 0xC800,
  H_JOYHELD = 0xFF80, H_JOYPRESSED = 0xFF81, H_LOCK = 0xFF98, H_DROPT = 0xFF99, H_FPD = 0xFF9A, H_FLASH = 0xFF9C,
  H_LINES = 0xFF9E, H_T1 = 0xFFA6, H_T2 = 0xFFA7, H_LEVEL = 0xFFA9, H_KEYREP = 0xFFAA, H_PAUSED = 0xFFAB,
  H_NEXT2 = 0xFFAE, H_MUSIC = 0xFFC1, H_STATE = 0xFFE1, H_FRAME = 0xFFE2, H_WIPE = 0xFFE3, H_SOFT = 0xFFE5,
  H_TOPLOCK = 0xFFFB
};

struct Tet {
  GB g; std::vector<uint8_t> movie; uint64_t frame = 0;
  static std::vector<uint8_t> load(const char *p) {
    std::vector<uint8_t> r(32768); FILE *f = fopen(p, "rb");
    if (!f || fread(r.data(), 1, 32768, f) != 32768) { fprintf(stderr, "cannot read ROM %s\n", p); exit(2); }
    fclose(f); return r;
  }
  uint8_t rd(uint16_t a) const { return gb_peek(&g, a); }
  void step(uint8_t joy) { movie.push_back(joy); gb_movie_frame(&g, frame, joy); frame++; }
  int state() const { return rd(H_STATE); }
  int lines() const { return rd(H_LINES) | rd(H_LINES + 1) << 8; }             // BCD
  int score() const { return rd(A_SCORE) | rd(A_SCORE + 1) << 8 | rd(A_SCORE + 2) << 16; } // BCD
  void tap(uint8_t j, int gap = 3) { step(j); for (int i = 0; i < gap; i++) step(0); }
  bool waitState(int s, int lim = 2000) { while (state() != s && lim--) step(0); return state() == s; }
  // Title -> A-type, given music (0..3, 3 = off) and level; returns at the first frame of play.
  bool start(const uint8_t *rom, int music, int level, int extra = 0) {
    gb_reset(&g, rom); movie.clear(); frame = 0;
    if (!waitState(0x35, 1000)) return false;
    step(0); tap(J_START, 0);
    if (!waitState(7)) return false;
    for (int i = 0; i < 4 + extra; i++) step(0);
    tap(J_START); if (!waitState(0xE)) return false;
    step(0); tap(J_A); if (!waitState(0xF)) return false;
    if (music & 2) tap(J_DOWN);
    if (music & 1) tap(J_RIGHT);
    tap(J_START); if (!waitState(0x11)) return false;
    step(0); step(0);
    if (level >= 5) tap(J_DOWN);
    for (int i = 0; i < level % 5; i++) tap(J_RIGHT);
    if (rd(0xFFC2) != level) return false;
    tap(J_START, 0); return waitState(0);
  }
  // Pause and unpause once. The pause jingle ends with sound channel 2 switched off, so
  // that channel's hidden waveform phase stands still for the rest of the game.
  bool pauseOnce(int frames = 60) { tap(J_START, frames); if (!rd(H_PAUSED)) return false; step(J_START); return !rd(H_PAUSED); }
};
