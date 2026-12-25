// gb.h - cycle-accurate DMG core for 32 KB ROM-only cartridges.
//
// Granularity: the CPU advances the rest of the machine one M-cycle (4 clocks)
// per bus access or internal cycle, access performed at the end of the M-cycle.
// PPU, APU frame sequencer and OAM DMA are event driven on a 64-bit clock.
// No pixels and no audio samples are produced, but the APU's *internal*
// counters (duty positions, LFSR, envelopes, lengths) are modelled so that
// "did the whole machine state repeat?" is a meaningful question.
#ifndef GB_H
#define GB_H
#include <stdint.h>
#include <stddef.h>
#include <string.h>

enum { rB, rC, rD, rE, rH, rL, rF, rA };

// GBFM joypad byte: Right Left Up Down A B Select Start = bits 0..7
enum { J_RIGHT=1, J_LEFT=2, J_UP=4, J_DOWN=8, J_A=16, J_B=32, J_SELECT=64, J_START=128 };

#define CLK_FRAME 70224u          // clocks in one LCD frame and one movie frame
#define T_NEVER   (~0ull)

typedef struct {
  uint8_t on, dac, vol, env_t, len_en;
  uint16_t len;
  uint16_t freq;          // 11 bit
  int32_t cnt;            // clocks until next waveform step (at sync time)
  uint8_t pos;            // duty position (0-7) or wave position (0-31)
  uint16_t lfsr;          // ch4
  // sweep (ch1)
  uint8_t sw_en, sw_t; uint16_t sw_shadow; uint8_t sw_neg_used;
} ApuCh;

typedef struct GB {
  // --- CPU
  uint8_t r[8]; uint16_t sp, pc;
  uint8_t ime, ei_delay, halted, halt_bug, locked;   // halted: 2 = HALT opcode just read, 1 = asleep
  // --- clocks. Only differences between these matter to the machine.
  uint64_t t;             // clocks since hand-off
  uint64_t next_ev;       // earliest pending event
  uint16_t div_off;       // DIV16 = (uint16_t)(t + div_off)
  uint8_t slow;           // some per-M-cycle unit is active
  // --- interrupt
  uint8_t ie, iff;
  // --- timer
  uint8_t tima, tma, tac, tima_st;
  // --- serial
  uint8_t sb, sc, sc_bits;
  // --- joypad
  uint8_t p1sel, joy, joylines;
  // --- DMA
  uint8_t dma_reg, dma_on, dma_idx, dma_delay, dma_bus; uint16_t dma_src; uint8_t dma_last;
  // --- PPU
  uint8_t lcdc, stat_en, scy, scx, ly, lyc, bgp, obp0, obp1, wy, wx;
  uint8_t mode;           // mode bits as read
  uint8_t line, ph;       // real line number and phase within line
  uint8_t cmp_valid, cmp_ly, coin;
  uint8_t src0, src1, src2, statline;
  uint8_t oam_rb, oam_wb, vram_rb, vram_wb;   // access blocks
  uint8_t win_line_used;
  uint64_t ppu_ev, line_t0; uint16_t m3pen;
  // --- APU
  uint8_t ar[0x30];       // FF10-FF3F raw (wave RAM at 0x20)
  uint8_t apu_on, fs; uint64_t apu_ev, apu_sync; ApuCh ch[4];
  // --- memory
  uint8_t vram[0x2000], wram[0x2000], oam[0xA0], hram[0x7F];
  // --- not machine state
  uint64_t req_t; uint8_t late;   // time of the event being handled; requests made in the last 2 clocks
  uint64_t vblanks;       // number of vblank interrupts requested so far
  uint64_t last_vblank_t; // time of the last one
  uint32_t div_reads;     // reads of FF04 since cleared by the host
  uint64_t div_read_t[8]; uint16_t div_read_pc[8]; uint16_t div_read_d16[8];
  uint32_t vram_drops;    // CPU writes to VRAM lost because the PPU was drawing
  uint8_t brk;            // set by LD B,B (mooneye test breakpoint)
  const uint8_t *rom;     // 32768 bytes
  uint8_t *flat;          // if set: 64 KB flat RAM bus (instruction tests only)
  uint8_t *buslog; int buslogn;
} GB;

extern uint16_t gb_handoff_div; extern int gb_handoff_line0;   // power-on phases (for sensitivity tests)
void gb_reset(GB *g, const uint8_t *rom);            // documented DMG hand-off state
void gb_step(GB *g);                                  // one instruction / dispatch / halt cycle
void gb_set_joy(GB *g, uint8_t joy);
void gb_run_until(GB *g, uint64_t t);                 // run while t < target
uint8_t gb_peek(const GB *g, uint16_t a);             // RAM/ROM only, no side effects
static inline uint16_t gb_div16(const GB *g){ return (uint16_t)(g->t + g->div_off); }

// Canonical serialisation (all times relative to now, host fields removed).
// part: 1 = everything the CPU can ever observe, 2 = APU internals, 3 = both.
size_t gb_canon(const GB *g, uint8_t *out, int part);
const char *gb_canon_name(size_t off, size_t *rel);     // names offset `off` of this thread's last gb_canon output
uint64_t gb_hash(const GB *g, int part);
uint64_t fnv1a(const void *p, size_t n);

ApuCh gb_phase(const GB *g, int c);                  // sound channel state brought up to now

// movie clock: byte i applies from the first instruction boundary >= i*CLK_FRAME
static inline void gb_movie_frame(GB *g, uint64_t i, uint8_t joy){
  gb_set_joy(g, joy); gb_run_until(g, (i+1)*(uint64_t)CLK_FRAME);
}
#endif
