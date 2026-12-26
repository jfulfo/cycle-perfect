// samecmp.c - when is each interrupt request readable in IF, and when does its handler start, from running code and
// from HALT? Runs the same programs in SameBoy (see build.sh) and in our core.
// usage: samecmp BOOT(timed like a DMG)     no cartridge data is needed except the header bytes given as ROM
#include "Core/gb.h"
#include "gb.h"
#include <stdio.h>
#include <stdlib.h>
static uint32_t px[65536]; static uint32_t rgb(GB_gameboy_t *g, uint8_t r, uint8_t a, uint8_t b){ return 0; } static void vb(GB_gameboy_t *g, GB_vblank_type_t t){}
static uint8_t hdr[32768], r[32768]; static GB_gameboy_t snap, g; static GB s; static int p;
#define E(...) do{ const uint8_t q_[] = { __VA_ARGS__ }; memcpy(r+p, q_, sizeof q_); p += sizeof q_; }while(0)
static long runs, bad, shown; static void nolog(GB_gameboy_t *g, const char *s, GB_log_attributes_t a){}
// how: 0 IF readable, 1 taken from NOPs, 2 taken from HALT
static void one(const char *nm, int how, int off, int stat, int lyc, int scx, int ie, int hn){
  memset(r, 0, sizeof r); memcpy(r+0x100, hdr+0x100, 0x50); r[0x100]=0; r[0x101]=0xC3; r[0x102]=0; r[0x103]=2;
  p = 0x200 + off; E(0x3E,scx, 0xE0,0x43, 0x3E,lyc, 0xE0,0x45, 0x3E,stat, 0xE0,0x41);
  if (ie == 4) E(0xAF, 0xE0,0x05, 0xE0,0x06, 0x3E,0xFD, 0xE0,0x05, 0x3E,0x05, 0xE0,0x07);
  if (ie == 8) E(0x3E,0x81, 0xE0,0x02);
  E(0x3E,ie, 0xE0,0xFF, 0xAF, 0xE0,0x0F, how ? 0xFB : 0x00); int w = p; if (how == 2) { p += hn; memset(r+p, 0x76, 64); }
  memcpy(&g, &snap, sizeof g); memcpy(g.rom, r, 32768); gb_reset(&s, r);
  uint64_t t = 0; long a = -1, b = -1; const uint64_t LIM = 40000;
  if (!how) { while (g.pc < w) t += GB_run(&g); while (a < 0 && t < 8*LIM) { if (g.io_registers[GB_IO_IF] & ie) a = t/8; t += GB_run(&g); }
    while (s.pc < w) gb_step(&s); while (b < 0 && s.t < 4*LIM) { gb_step(&s); if (s.iff & ie) b = s.t/4 - 1; } }
  else { while (g.pc >= 0x100 && t < 8*LIM) t += GB_run(&g); if (g.pc < 0x100) a = t/8 - 5; while (s.pc >= 0x100 && s.t < 4*LIM) gb_step(&s); if (s.pc < 0x100) b = s.t/4 - 5; }
  runs++; if (a != b) { bad++; if (shown++ < 24) printf("%s %s off %d stat %02X lyc %d scx %d haltnops %d: SameBoy %ld, ours %ld\n", nm, how==2?"HALT":how?"NOPs":"IF  ", off, stat, lyc, scx, hn, a, b); }
}
int main(int c, char **v){
  FILE *f = fopen(v[1], "rb"); if (!f || fread(hdr, 1, 32768, f) != 32768) return 2; fclose(f);
  GB_init(&snap, GB_MODEL_DMG_B); GB_set_pixels_output(&snap, px); GB_set_rgb_encode_callback(&snap, rgb); GB_set_vblank_callback(&snap, vb); GB_set_turbo_mode(&snap, 1, 1); GB_set_log_callback(&snap, nolog);
  if (GB_load_boot_rom(&snap, v[2])) return 2; GB_load_rom_from_buffer(&snap, hdr, 32768);
  while (!(snap.boot_rom_finished && snap.pc == 0x100)) GB_run(&snap);
  int step = c > 3 ? atoi(v[3]) : 37;
#define SEC(name, ...) do{ long r0 = runs, b0 = bad; shown = 0; for (int how = 0; how < 3; how++) for (int off = 0; off < 17700; off += step) { int hn = off % 5; __VA_ARGS__ } printf("== %-28s %ld runs, %ld differ\n", name, runs - r0, bad - b0); }while(0)
  SEC("VBlank", one("VBlank", how, off, 0, 255, 0, 1, hn););
  SEC("mode 1", one("mode1", how, off, 0x10, 255, 0, 2, hn););
  SEC("mode 2", one("mode2", how, off, 0x20, 255, 0, 2, hn););
  SEC("LYC", one("LYC", how, off, 0x40, (off/114*7) % 154, 0, 2, hn););
  SEC("LYC=0", one("LYC0", how, off, 0x40, 0, 0, 2, hn););
  SEC("LYC=153", one("LYC153", how, off, 0x40, 153, 0, 2, hn););
  for (int x = 0; x < 8; x++) { char n[32]; sprintf(n, "mode 0, SCX=%d", x); SEC(n, one("mode0", how, off, 0x08, 255, x, 2, hn);); }
  for (int e = 1; e < 16; e++) { char n[32]; sprintf(n, "STAT enables %02X", e << 3); SEC(n, one("combo", how, off, e << 3, 100, off % 8, 2, hn);); }
  SEC("timer", one("timer", how, off, 0, 255, 0, 4, hn););
  SEC("serial", one("serial", how, off, 0, 255, 0, 8, hn););
  printf("samecmp: %ld runs, %ld differ\n", runs, bad); return bad != 0;
}
