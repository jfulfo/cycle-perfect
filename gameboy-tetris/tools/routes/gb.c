// gb.c - see gb.h. Written from Pan Docs and the mooneye test descriptions.
#include "gb.h"
#define UNLIKELY(x) __builtin_expect(!!(x),0)
#define LIKELY(x) __builtin_expect(!!(x),1)

// Interrupt timing. A CPU access in the M-cycle ending at time t sees every request made up to t. The CPU
// decides at that same moment whether the opcode it is about to fetch is replaced by a dispatch, so
// "interrupt taken instead of the fetch in M-cycle n" and "IF bit readable in M-cycle n" are the same n, for
// every source. In HALT the decision is made half an M-cycle earlier: a request made in the last 2 clocks
// (g->late) wakes the CPU one M-cycle later.
static void events(GB *g);
static inline void tick(GB *g){ g->t += 4; if (UNLIKELY(g->t >= g->next_ev)) events(g); }

// ------------------------------------------------------------------ APU
static const uint8_t ar_mask[0x20] = {
  0x80,0x3F,0x00,0xFF,0xBF, 0xFF,0x3F,0x00,0xFF,0xBF, 0x7F,0xFF,0x9F,0xFF,0xBF,
  0xFF,0xFF,0x00,0x00,0xBF, 0x00,0x00,0x70, 0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF };

static uint32_t ch_period(const GB *g, int c){
  const ApuCh *h = &g->ch[c];
  if (c < 2) return (2048u - h->freq) * 4;
  if (c == 2) return (2048u - h->freq) * 2;
  uint8_t v = g->ar[0x12]; int s = v >> 4; if (s >= 14) return 0;
  uint32_t d = (v & 7) ? (uint32_t)(v & 7) * 16 : 8;
  return d << s;
}
static void lfsr_steps(GB *g, uint64_t n){
  ApuCh *h = &g->ch[3]; int narrow = g->ar[0x12] & 8;
  if (!narrow && n > 32767) n %= 32767;
  if (narrow && n > 32767*127ull) n = 32767 + (n - 32767) % 127;
  while (n--) {
    uint16_t b = (h->lfsr ^ (h->lfsr >> 1)) & 1;
    h->lfsr = (h->lfsr >> 1) | (b << 14);
    if (narrow) h->lfsr = (h->lfsr & ~0x40) | (b << 6);
  }
}
static void apu_sync(GB *g){
  uint64_t el0 = g->t - g->apu_sync; g->apu_sync = g->t;
  if (!el0 || !g->apu_on) return;
  for (int c = 0; c < 4; c++) {
    ApuCh *h = &g->ch[c]; if (!h->on) continue;
    uint32_t per = ch_period(g, c); if (!per) continue;
    uint64_t el = el0;
    if (el < (uint64_t)h->cnt) { h->cnt -= (int32_t)el; continue; }
    el -= h->cnt; uint64_t n = 1 + el / per; h->cnt = (int32_t)(per - el % per);
    if (c < 2) h->pos = (h->pos + n) & 7;
    else if (c == 2) h->pos = (h->pos + n) & 31;
    else lfsr_steps(g, n);
  }
}
static int sweep_calc(GB *g, int *over){
  ApuCh *h = &g->ch[0]; int sh = g->ar[0] & 7; int d = h->sw_shadow >> sh; int f;
  if (g->ar[0] & 8) { f = h->sw_shadow - d; h->sw_neg_used = 1; } else f = h->sw_shadow + d;
  *over = f > 2047; if (*over) h->on = 0; return f;
}
static void apu_fs_step(GB *g){
  if (!g->apu_on) return;
  apu_sync(g);
  int s = g->fs; g->fs = (s + 1) & 7;
  if (!(s & 1)) for (int c = 0; c < 4; c++) { ApuCh *h = &g->ch[c];
    if (h->len_en && h->len) if (--h->len == 0) h->on = 0; }
  if (s == 2 || s == 6) { ApuCh *h = &g->ch[0]; int per = (g->ar[0] >> 4) & 7;
    if (h->sw_t) h->sw_t--;
    if (h->sw_t == 0) { h->sw_t = per ? per : 8;
      if (h->sw_en && per) { int o; int f = sweep_calc(g, &o);
        if (!o && (g->ar[0] & 7)) { h->sw_shadow = h->freq = f; g->ar[3] = f; g->ar[4] = (g->ar[4] & ~7) | (f >> 8); sweep_calc(g, &o); } } } }
  if (s == 7) for (int c = 0; c < 4; c++) { if (c == 2) continue; ApuCh *h = &g->ch[c];
    uint8_t e = g->ar[c*5 + 2]; if (!h->on || !(e & 7)) continue;
    if (h->env_t) h->env_t--;
    if (!h->env_t) { h->env_t = e & 7; if ((e & 8) && h->vol < 15) h->vol++; else if (!(e & 8) && h->vol) h->vol--; } }
}
static uint8_t apu_read(GB *g, int r){            // r = addr-0xFF10
  if (r >= 0x20) return g->ch[2].on ? 0xFF : g->ar[r];
  if (r == 0x16) { return 0x70 | (g->apu_on ? 0x80 : 0) | g->ch[0].on | g->ch[1].on<<1 | g->ch[2].on<<2 | g->ch[3].on<<3; }
  return g->ar[r] | ar_mask[r];
}
static void apu_write(GB *g, int r, uint8_t v){
  apu_sync(g);
  if (r >= 0x20) { if (!g->ch[2].on) g->ar[r] = v; return; }
  if (r == 0x16) {
    if (!(v & 0x80) && g->apu_on) { memset(g->ar, 0, 0x16); uint16_t l[4]; for (int c=0;c<4;c++) l[c]=g->ch[c].len;
      memset(g->ch, 0, sizeof g->ch); for (int c=0;c<4;c++) g->ch[c].len=l[c]; g->apu_on = 0; }
    else if ((v & 0x80) && !g->apu_on) { g->apu_on = 1; g->fs = 0; }
    return;
  }
  if (r > 0x16) return;
  if (!g->apu_on) { if (r == 1 || r == 6) g->ch[r/5].len = 64 - (v & 63); else if (r == 0x0B) g->ch[2].len = 256 - v; else if (r == 0x10) g->ch[3].len = 64 - (v & 63); return; }
  uint8_t old = g->ar[r]; g->ar[r] = v;
  if (r >= 0x14) return;
  int c = r / 5, k = r % 5; ApuCh *h = &g->ch[c];
  switch (k) {
  case 0:
    if (c == 0) { if ((old & 8) && !(v & 8) && h->sw_neg_used) h->on = 0; }
    if (c == 2) { h->dac = v >> 7; if (!h->dac) h->on = 0; }
    break;
  case 1: h->len = (c == 2) ? 256 - v : 64 - (v & 63); break;
  case 2: if (c != 2) { h->dac = (v & 0xF8) != 0; if (!h->dac) h->on = 0; } break;
  case 3: if (c != 3) h->freq = (h->freq & 0x700) | v; break;
  case 4: {
    if (c != 3) h->freq = (h->freq & 0xFF) | (v & 7) << 8;
    int was = h->len_en; h->len_en = (v >> 6) & 1; int half = g->fs & 1;   // next step will not clock length
    if (!was && h->len_en && half && h->len) if (--h->len == 0 && !(v & 0x80)) h->on = 0;
    if (v & 0x80) {
      if (h->len == 0) { h->len = c == 2 ? 256 : 64; if (h->len_en && half) h->len--; }
      h->on = h->dac; h->cnt = (int32_t)ch_period(g, c); if (c == 2) h->pos = 0;
      if (c == 3) h->lfsr = 0x7FFF;
      if (c != 2) { h->vol = g->ar[c*5+2] >> 4; h->env_t = g->ar[c*5+2] & 7; }
      if (c == 0) { int per = (g->ar[0] >> 4) & 7; h->sw_shadow = h->freq; h->sw_t = per ? per : 8; h->sw_neg_used = 0;
        h->sw_en = per || (g->ar[0] & 7); int o; if (g->ar[0] & 7) sweep_calc(g, &o); }
    } break; }
  }
}

// ------------------------------------------------------------------ PPU
static inline void request(GB *g, uint8_t bit){ g->iff |= bit; if (g->t - g->req_t < 2) g->late |= bit; }
static void stat_update(GB *g){
  if (g->lcdc & 0x80) g->coin = g->cmp_valid && g->cmp_ly == g->lyc;   // LCD off: comparator frozen
  uint8_t e = g->stat_en;
  uint8_t l = (g->src0 && (e & 8)) || (g->src1 && (e & 0x10)) || (g->src2 && (e & 0x20)) || (g->coin && (e & 0x40));
  if (l && !g->statline) request(g, 2);
  g->statline = l;
}
static int mode3_penalty(GB *g){
  int pen = g->scx & 7;
  if (g->lcdc & 2) {
    int h = g->lcdc & 4 ? 16 : 8, n = 0; uint8_t xs[10];
    for (int i = 0; i < 40 && n < 10; i++) { int y = g->oam[i*4] - 16; if (g->line >= y && g->line < y + h) xs[n++] = g->oam[i*4+1]; }
    for (int i = 1; i < n; i++) for (int j = i; j && xs[j] < xs[j-1]; j--) { uint8_t t = xs[j]; xs[j] = xs[j-1]; xs[j-1] = t; }
    int lasttile = -1;
    for (int i = 0; i < n; i++) { if (xs[i] >= 168) continue; int px = xs[i] + (g->scx & 7); int tile = px >> 3; pen += 6;
      if (tile != lasttile) { int w = 5 - (px & 7); if (w > 0) pen += w; lasttile = tile; } }
  }
  if ((g->lcdc & 0x20) && g->line >= g->wy && g->wx <= 166) pen += 6;
  return pen;
}
enum { P_START, P_OAM, P_PRE3, P_MODE3, P_HIRQ, P_HVIS, P_V4, P_V8, P_V12 };
#define NEXT(phase,dot) do{ g->ph=(phase); g->ppu_ev=g->line_t0+(dot); }while(0)
static void ppu_event(GB *g){
  switch (g->ph) {
  case P_START:                                 // dot 0 of a line; g->line already set
    g->ly = g->line; if (g->line != 144) g->src0 = 0;        // where the mode changes at dot 4, the old source holds until then
    if (g->line < 144) {
      g->mode = 0; g->oam_rb = 1; g->oam_wb = 0;
      if (g->line) { g->cmp_valid = 0; g->src2 = 1; } else { g->cmp_valid = 1; g->cmp_ly = 0; }
      stat_update(g); NEXT(P_OAM, 2);
    } else {
      if (g->line == 144) { g->mode = 0; g->src2 = 1; }
      g->cmp_valid = 0; stat_update(g); NEXT(P_V4, g->line == 153 ? 4 : 2);
    }
    break;
  case P_OAM:
    g->mode = 2; g->cmp_valid = 1; g->cmp_ly = g->line; g->oam_wb = 1; g->src1 = 0; g->src2 = 1; stat_update(g); g->src2 = 0; stat_update(g); NEXT(P_PRE3, 80); break;
  case P_PRE3: g->oam_wb = 0; g->vram_rb = 1; NEXT(P_MODE3, 84); break;
  case P_MODE3: g->mode = 3; g->oam_rb = g->oam_wb = g->vram_rb = g->vram_wb = 1; g->src2 = 0; stat_update(g);
    g->m3pen = mode3_penalty(g); NEXT(P_HVIS, 253 + g->m3pen); break;
  case P_HVIS: g->mode = 0; g->oam_rb = g->oam_wb = g->vram_rb = g->vram_wb = 0; NEXT(P_HIRQ, 254 + g->m3pen); break;
  case P_HIRQ: g->src0 = 1; stat_update(g);
    { uint64_t n = g->line_t0 + 456; g->line_t0 = n; g->line++; g->ph = P_START; g->ppu_ev = n; } break;
  case P_V4:
    if (g->line == 144) { g->mode = 1; g->src0 = 0; g->src1 = 1; request(g, 1); g->vblanks++; g->last_vblank_t = g->t; stat_update(g); g->src2 = 0; }
    g->cmp_valid = 1; g->cmp_ly = g->line;
    if (g->line == 153) { g->ly = 0; stat_update(g); NEXT(P_V8, 6); break; }
    stat_update(g);
    g->line_t0 += 456; g->line++; g->ph = P_START; g->ppu_ev = g->line_t0; break;
  case P_V8: g->cmp_valid = 0; stat_update(g); NEXT(P_V12, 10); break;
  case P_V12: g->cmp_valid = 1; g->cmp_ly = 0; stat_update(g);
    g->line_t0 += 456; g->line = 0; g->ph = P_START; g->ppu_ev = g->line_t0; break;
  }
}
static void lcdc_write(GB *g, uint8_t v){
  uint8_t old = g->lcdc; g->lcdc = v;
  if ((old ^ v) & 0x80) {
    g->src0 = g->src1 = g->src2 = 0; g->oam_rb = g->oam_wb = g->vram_rb = g->vram_wb = 0; g->mode = 0; g->ly = 0; g->line = 0;
    if (v & 0x80) { g->cmp_valid = 1; g->cmp_ly = 0; g->line_t0 = g->t - 4; NEXT(P_MODE3, 84); stat_update(g); }
    else { g->ppu_ev = T_NEVER; g->ph = 0; g->line_t0 = 0; g->m3pen = 0; stat_update(g); }
    g->next_ev = 0;
  }
}

// ------------------------------------------------------------------ slow units
static const uint8_t tac_bit[4] = { 9, 3, 5, 7 };
static inline int tim_sig(const GB *g, uint16_t d){ return (g->tac & 4) && ((d >> tac_bit[g->tac & 3]) & 1); }
static void tima_inc(GB *g){ if (++g->tima == 0) { g->tima_st = 1; g->slow = 1; } }
static uint8_t bus_read_dma(GB *g, uint16_t a){
  if (a >= 0xE000) a -= 0x2000;
  if (g->flat) return g->flat[a];
  if (a < 0x8000) return g->rom[a]; if (a < 0xA000) return g->vram[a & 0x1FFF];
  if (a < 0xC000) return 0xFF; return g->wram[a & 0x1FFF];
}
static void set_slow(GB *g){
  g->slow = (g->tac & 4) || g->tima_st || g->dma_on || g->dma_delay || (g->sc & 0x81) == 0x81; g->next_ev = 0;
}
static void slow_tick(GB *g){
  uint16_t d1 = gb_div16(g), d0 = d1 - 4;
  if (g->tima_st == 2) g->tima_st = 0;
  if (g->tima_st == 1) { g->tima = g->tma; g->req_t = g->t; request(g, 4); g->tima_st = 2; }
  if (tim_sig(g, d0) && !tim_sig(g, d1)) tima_inc(g);
  if ((g->sc & 0x81) == 0x81 && (d1 & 0x1FF) == 0) {   // falling edge of divider bit 8
    g->sb = g->sb << 1 | 1; if (++g->sc_bits == 8) { g->sc_bits = 0; g->sc &= 0x7F; g->req_t = g->t; request(g, 8); } }
  if (g->dma_delay && --g->dma_delay == 0) { g->dma_on = 1; g->dma_idx = 0; g->dma_src = g->dma_reg << 8; }
  if (g->dma_on) { if (g->dma_idx == 160) g->dma_on = 0; else { g->dma_last = bus_read_dma(g, g->dma_src + g->dma_idx); g->oam[g->dma_idx++] = g->dma_last; } }
  g->slow = (g->tac & 4) || g->tima_st || g->dma_on || g->dma_delay || (g->sc & 0x81) == 0x81;
}
static void events(GB *g){
  if (g->slow) slow_tick(g);
  while (g->ppu_ev <= g->t) { g->req_t = g->ppu_ev; ppu_event(g); }
  while (g->apu_ev <= g->t) { apu_fs_step(g); g->apu_ev += 8192; }
  uint64_t n = g->ppu_ev < g->apu_ev ? g->ppu_ev : g->apu_ev;
  if (g->slow && g->t + 4 < n) n = g->t + 4;
  g->next_ev = n;
}

// ------------------------------------------------------------------ joypad
static void joy_update(GB *g){
  uint8_t l = 0;                                   // 1 = line pulled low
  if (!(g->p1sel & 0x10)) l |= g->joy & 15;
  if (!(g->p1sel & 0x20)) l |= g->joy >> 4;
  if (l & ~g->joylines) g->iff |= 16;
  g->joylines = l;
}
void gb_set_joy(GB *g, uint8_t joy){ if (g->joy != joy) { g->joy = joy; joy_update(g); } }

// ------------------------------------------------------------------ bus
static uint8_t io_read(GB *g, uint16_t a){
  switch (a & 0xFF) {
  case 0x00: return 0xC0 | g->p1sel | (~g->joylines & 0xF);
  case 0x01: return g->sb; case 0x02: return g->sc | 0x7E;
  case 0x04: { uint16_t d = gb_div16(g); int k = g->div_reads & 7; g->div_read_t[k] = g->t; g->div_read_pc[k] = g->pc; g->div_read_d16[k] = d; g->div_reads++; return d >> 8; }
  case 0x05: return g->tima; case 0x06: return g->tma; case 0x07: return g->tac | 0xF8;
  case 0x0F: return g->iff | 0xE0;
  case 0x40: return g->lcdc; case 0x41: return 0x80 | g->stat_en | g->coin << 2 | g->mode;
  case 0x42: return g->scy; case 0x43: return g->scx; case 0x44: return g->ly; case 0x45: return g->lyc;
  case 0x46: return g->dma_reg; case 0x47: return g->bgp; case 0x48: return g->obp0; case 0x49: return g->obp1;
  case 0x4A: return g->wy; case 0x4B: return g->wx;
  }
  if (a >= 0xFF10 && a < 0xFF40) return apu_read(g, a - 0xFF10);
  return 0xFF;
}
static void io_write(GB *g, uint16_t a, uint8_t v){
  switch (a & 0xFF) {
  case 0x00: g->p1sel = v & 0x30; joy_update(g); return;
  case 0x01: g->sb = v; return;
  case 0x02: g->sc = v & 0x81; g->sc_bits = 0; set_slow(g); return;
  case 0x04: { uint16_t d = gb_div16(g); g->div_off = (uint16_t)(0 - g->t);
    if (tim_sig(g, d)) tima_inc(g);
    if (d & 0x1000) apu_fs_step(g);
    g->apu_ev = g->t + 8192;
    if ((g->sc & 0x81) == 0x81 && (d & 0x100)) { g->sb = g->sb << 1 | 1; if (++g->sc_bits == 8) { g->sc_bits = 0; g->sc &= 0x7F; g->iff |= 8; } }
    set_slow(g); return; }
  case 0x05: if (g->tima_st == 2) return; if (g->tima_st == 1) g->tima_st = 0; g->tima = v; return;
  case 0x06: g->tma = v; if (g->tima_st == 2) g->tima = v; return;
  case 0x07: { int o = tim_sig(g, gb_div16(g)); g->tac = v & 7; if (o && !tim_sig(g, gb_div16(g))) tima_inc(g);
    set_slow(g); return; }
  case 0x0F: g->iff = v & 0x1F; return;
  case 0x40: lcdc_write(g, v); return;
  case 0x41: if (g->lcdc & 0x80) { // DMG quirk: behaves as if all enables were set for one cycle. The mode 2
      g->stat_en = 0x78; stat_update(g); }                 // source is only a pulse, so nothing happens during the rest of mode 2 (gambatte m1/lycint_*)
    g->stat_en = v & 0x78; stat_update(g); return;
  case 0x42: g->scy = v; return; case 0x43: g->scx = v; return; case 0x44: return;
  case 0x45: g->lyc = v; stat_update(g); return;
  case 0x46: g->dma_reg = v; g->dma_delay = 2; set_slow(g); return;
  case 0x47: g->bgp = v; return; case 0x48: g->obp0 = v; return; case 0x49: g->obp1 = v; return;
  case 0x4A: g->wy = v; return; case 0x4B: g->wx = v; return;
  }
  if (a >= 0xFF10 && a < 0xFF40) apu_write(g, a - 0xFF10, v);
}
static inline int dma_conflict(const GB *g, uint16_t a){
  if (a >= 0xFE00) return 0;
  uint16_t s = g->dma_src >= 0xE000 ? g->dma_src - 0x2000 : g->dma_src;
  return ((s >> 13) == 4) == ((a >> 13) == 4);
}
// instruction tests: entry i describes M-cycle i as addr lo, addr hi, value, 1=read 2=write
static void buslog(GB *g, uint16_t a, uint8_t v, int kind){
  uint64_t i = g->t / 4 - 1; if (!g->buslog || i >= (uint64_t)g->buslogn) return;
  uint8_t *e = g->buslog + 4*i; e[0] = (uint8_t)a; e[1] = a >> 8; e[2] = v; e[3] = (uint8_t)kind;
}
static uint8_t rd(GB *g, uint16_t a){
  if (UNLIKELY(g->flat != 0)) { buslog(g, a, g->flat[a], 1); return g->flat[a]; }
  if (UNLIKELY(g->dma_on) && dma_conflict(g, a)) return g->dma_last;
  if (a < 0x8000) return g->rom[a];
  if (a >= 0xC000 && a < 0xFE00) return g->wram[a & 0x1FFF];
  if (a >= 0xFF80) return a == 0xFFFF ? g->ie : g->hram[a - 0xFF80];
  if (a < 0xA000) return g->vram_rb ? 0xFF : g->vram[a & 0x1FFF];
  if (a < 0xC000) return 0xFF;
  if (a < 0xFEA0) return (g->oam_rb || g->dma_on) ? 0xFF : g->oam[a - 0xFE00];
  if (a < 0xFF00) return (g->oam_rb || g->dma_on) ? 0xFF : 0x00;
  return io_read(g, a);
}
static void wr(GB *g, uint16_t a, uint8_t v){
  if (UNLIKELY(g->flat != 0)) { buslog(g, a, v, 2); g->flat[a] = v; return; }
  if (UNLIKELY(g->dma_on) && dma_conflict(g, a)) return;
  if (a < 0x8000) return;                                   // ROM-only cartridge
  if (a >= 0xC000 && a < 0xFE00) { g->wram[a & 0x1FFF] = v; return; }
  if (a >= 0xFF80) { if (a == 0xFFFF) g->ie = v; else g->hram[a - 0xFF80] = v; return; }
  if (a < 0xA000) { if (!g->vram_wb) g->vram[a & 0x1FFF] = v; else g->vram_drops++; return; }
  if (a < 0xC000) return;
  if (a < 0xFEA0) { if (!g->oam_wb && !g->dma_on) g->oam[a - 0xFE00] = v; return; }
  if (a < 0xFF00) return;
  io_write(g, a, v);
}
uint8_t gb_peek(const GB *g, uint16_t a){
  if (a < 0x8000) return g->rom[a]; if (a < 0xA000) return g->vram[a & 0x1FFF];
  if (a >= 0xC000 && a < 0xFE00) return g->wram[a & 0x1FFF];
  if (a >= 0xFE00 && a < 0xFEA0) return g->oam[a - 0xFE00];
  if (a >= 0xFF80 && a < 0xFFFF) return g->hram[a - 0xFF80]; return 0xFF;
}

// ------------------------------------------------------------------ CPU
static inline uint8_t R(GB *g, uint16_t a){ tick(g); return rd(g, a); }
static inline void W(GB *g, uint16_t a, uint8_t v){ tick(g); wr(g, a, v); }
static inline uint8_t imm(GB *g){ uint8_t v = R(g, g->pc); g->pc++; return v; }
static inline uint16_t imm16(GB *g){ uint8_t l = imm(g); return l | imm(g) << 8; }
#define A g->r[rA]
#define F g->r[rF]
#define HL (g->r[rH]<<8|g->r[rL])
#define SETHL(v) do{ uint16_t _v=(v); g->r[rH]=_v>>8; g->r[rL]=(uint8_t)_v; }while(0)
#define FZ 0x80
#define FN 0x40
#define FH 0x20
#define FC 0x10
// operand index 6 is (HL), 7 is A; storage index 6 is F, so register operands
// 0-5 and 7 map directly.
static inline uint16_t rp(GB *g, int i){ return i==3 ? g->sp : g->r[i*2]<<8 | g->r[i*2+1]; }
static inline void srp(GB *g, int i, uint16_t v){ if (i==3) g->sp = v; else { g->r[i*2] = v>>8; g->r[i*2+1] = (uint8_t)v; } }
static inline uint8_t g8(GB *g, int i){ return i==6 ? R(g, HL) : g->r[i]; }
static inline void s8(GB *g, int i, uint8_t v){ if (i==6) W(g, HL, v); else g->r[i] = v; }
static void push(GB *g, uint16_t v){ tick(g); g->sp--; W(g, g->sp, v>>8); g->sp--; W(g, g->sp, (uint8_t)v); }
static uint16_t pop(GB *g){ uint8_t l = R(g, g->sp++); return l | R(g, g->sp++) << 8; }
static void alu(GB *g, int op, uint8_t v){
  int a = A, c = (F >> 4) & 1, r;
  switch (op) {
  case 0: case 1: if (op == 0) c = 0; r = a + v + c; F = ((r & 0xFF) ? 0 : FZ) | (((a & 15) + (v & 15) + c > 15) ? FH : 0) | (r > 255 ? FC : 0); A = r; break;
  case 2: case 3: case 7: if (op != 3) c = 0; r = a - v - c; F = ((r & 0xFF) ? 0 : FZ) | FN | (((a & 15) - (v & 15) - c < 0) ? FH : 0) | (r < 0 ? FC : 0); if (op != 7) A = r; break;
  case 4: A = a & v; F = (A ? 0 : FZ) | FH; break;
  case 5: A = a ^ v; F = A ? 0 : FZ; break;
  case 6: A = a | v; F = A ? 0 : FZ; break;
  }
}
static int cond(GB *g, int c){ switch (c) { case 0: return !(F & FZ); case 1: return !!(F & FZ); case 2: return !(F & FC); } return !!(F & FC); }
static uint8_t shf(GB *g, int op, uint8_t v){
  int c = (F >> 4) & 1, o; uint8_t r;
  switch (op) {
  case 0: o = v >> 7; r = v << 1 | o; break; case 1: o = v & 1; r = v >> 1 | o << 7; break;
  case 2: o = v >> 7; r = v << 1 | c; break; case 3: o = v & 1; r = v >> 1 | c << 7; break;
  case 4: o = v >> 7; r = v << 1; break; case 5: o = v & 1; r = v >> 1 | (v & 0x80); break;
  case 6: o = 0; r = v << 4 | v >> 4; break; default: o = v & 1; r = v >> 1; break;
  }
  F = (r ? 0 : FZ) | (o ? FC : 0); return r;
}
static void cb(GB *g){
  uint8_t op = imm(g); int i = op & 7, b = (op >> 3) & 7; uint8_t v = g8(g, i);
  switch (op >> 6) {
  case 0: v = shf(g, b, v); s8(g, i, v); break;
  case 1: F = (F & FC) | FH | ((v >> b) & 1 ? 0 : FZ); break;
  case 2: s8(g, i, v & ~(1 << b)); break;
  case 3: s8(g, i, v | 1 << b); break;
  }
}
static void dispatch(GB *g){
  g->ime = 0; tick(g);                                      // the first M-cycle has already passed
  g->sp--; W(g, g->sp, g->pc >> 8);
  uint8_t e = g->ie; g->sp--; tick(g); uint8_t q = e & g->iff & 0x1F; wr(g, g->sp, (uint8_t)g->pc);
  if (q) { int n = __builtin_ctz(q); g->iff &= ~(1 << n); g->pc = 0x40 + 8*n; } else g->pc = 0;
  tick(g);
}
void gb_step(GB *g){
  g->late = 0; tick(g);                                     // first M-cycle of whatever comes next
  if (UNLIKELY(g->locked)) return;
  if (UNLIKELY(g->halted)) {
    if (g->halted == 2) {                                    // the end of the HALT opcode's own M-cycle: not asleep yet
      g->halted = 1; if (!(g->ie & g->iff & 0x1F)) return;
      if (g->ime) g->pc--; else g->halt_bug = 1;             // HALT is not completed: the handler returns to it, or the next opcode is read twice
    } else if (!(g->ie & g->iff & ~g->late & 0x1F)) return;
    g->halted = 0;
  }
  if (UNLIKELY(g->ime && (g->ie & g->iff & 0x1F))) { dispatch(g); return; }
  if (UNLIKELY(g->ei_delay)) { g->ei_delay = 0; g->ime = 1; }   // EI takes effect after the instruction that follows it
  uint8_t op = rd(g, g->pc);
  if (UNLIKELY(g->halt_bug)) g->halt_bug = 0; else g->pc++;
  int x = op >> 6, y = (op >> 3) & 7, z = op & 7;
  if (x == 1) {
    if (op == 0x76) {
      g->halted = 2; return; }
    if (op == 0x40) g->brk = 1;
    uint8_t v = g8(g, z); s8(g, y, v); return;
  }
  if (x == 2) { alu(g, y, g8(g, z)); return; }
  switch (op) {
  case 0x00: break;
  case 0x01: case 0x11: case 0x21: case 0x31: srp(g, op>>4, imm16(g)); break;
  case 0x02: W(g, rp(g,0), A); break;  case 0x12: W(g, rp(g,1), A); break;
  case 0x22: W(g, HL, A); SETHL(HL+1); break; case 0x32: W(g, HL, A); SETHL(HL-1); break;
  case 0x0A: A = R(g, rp(g,0)); break; case 0x1A: A = R(g, rp(g,1)); break;
  case 0x2A: A = R(g, HL); SETHL(HL+1); break; case 0x3A: A = R(g, HL); SETHL(HL-1); break;
  case 0x03: case 0x13: case 0x23: case 0x33: tick(g); srp(g, op>>4, rp(g, op>>4)+1); break;
  case 0x0B: case 0x1B: case 0x2B: case 0x3B: tick(g); srp(g, op>>4, rp(g, op>>4)-1); break;
  case 0x04: case 0x0C: case 0x14: case 0x1C: case 0x24: case 0x2C: case 0x34: case 0x3C: {
    uint8_t v = g8(g, y) + 1; F = (F & FC) | (v ? 0 : FZ) | ((v & 15) ? 0 : FH); s8(g, y, v); break; }
  case 0x05: case 0x0D: case 0x15: case 0x1D: case 0x25: case 0x2D: case 0x35: case 0x3D: {
    uint8_t v = g8(g, y) - 1; F = (F & FC) | FN | (v ? 0 : FZ) | ((v & 15) == 15 ? FH : 0); s8(g, y, v); break; }
  case 0x06: case 0x0E: case 0x16: case 0x1E: case 0x26: case 0x2E: case 0x36: case 0x3E: { uint8_t v = imm(g); s8(g, y, v); break; }
  case 0x07: case 0x0F: case 0x17: case 0x1F: A = shf(g, y, A); F &= FC; break;
  case 0x08: { uint16_t a = imm16(g); W(g, a, (uint8_t)g->sp); W(g, a+1, g->sp>>8); break; }
  case 0x09: case 0x19: case 0x29: case 0x39: { int a = HL, b = rp(g, op>>4), r = a + b; tick(g);
    F = (F & FZ) | (((a & 0xFFF) + (b & 0xFFF)) > 0xFFF ? FH : 0) | (r > 0xFFFF ? FC : 0); SETHL(r); break; }
  case 0x10: g->pc++; g->locked = 1; break;                 // STOP: not used by this game; treated as a lock-up
  case 0x18: { int8_t e = imm(g); tick(g); g->pc += e; break; }
  case 0x20: case 0x28: case 0x30: case 0x38: { int8_t e = imm(g); if (cond(g, y-4)) { tick(g); g->pc += e; } break; }
  case 0x27: { int a = A, c = F & FC; if (F & FN) { if (F & FH) a -= 6; if (c) a -= 0x60; }
    else { if ((F & FH) || (A & 15) > 9) a += 6; if (c || A > 0x99) { a += 0x60; c = FC; } }
    A = a; F = (F & FN) | (A ? 0 : FZ) | c; break; }
  case 0x2F: A = ~A; F |= FN | FH; break;
  case 0x37: F = (F & FZ) | FC; break;
  case 0x3F: F = (F & (FZ|FC)) ^ FC; break;
  case 0xC0: case 0xC8: case 0xD0: case 0xD8: tick(g); if (cond(g, y)) { uint16_t a = pop(g); tick(g); g->pc = a; } break;
  case 0xC1: case 0xD1: case 0xE1: srp(g, (op>>4)&3, pop(g)); break;
  case 0xF1: { uint16_t v = pop(g); A = v >> 8; F = v & 0xF0; break; }
  case 0xC5: case 0xD5: case 0xE5: push(g, rp(g, (op>>4)&3)); break;
  case 0xF5: push(g, A<<8 | F); break;
  case 0xC2: case 0xCA: case 0xD2: case 0xDA: { uint16_t a = imm16(g); if (cond(g, y)) { tick(g); g->pc = a; } break; }
  case 0xC3: { uint16_t a = imm16(g); tick(g); g->pc = a; break; }
  case 0xC4: case 0xCC: case 0xD4: case 0xDC: { uint16_t a = imm16(g); if (cond(g, y)) { push(g, g->pc); g->pc = a; } break; }
  case 0xCD: { uint16_t a = imm16(g); push(g, g->pc); g->pc = a; break; }
  case 0xC6: case 0xCE: case 0xD6: case 0xDE: case 0xE6: case 0xEE: case 0xF6: case 0xFE: alu(g, y, imm(g)); break;
  case 0xC7: case 0xCF: case 0xD7: case 0xDF: case 0xE7: case 0xEF: case 0xF7: case 0xFF: push(g, g->pc); g->pc = op & 0x38; break;
  case 0xC9: { uint16_t a = pop(g); tick(g); g->pc = a; break; }
  case 0xD9: { uint16_t a = pop(g); tick(g); g->pc = a; g->ime = 1; break; }
  case 0xCB: cb(g); break;
  case 0xE0: { uint8_t n = imm(g); W(g, 0xFF00|n, A); break; }
  case 0xF0: { uint8_t n = imm(g); A = R(g, 0xFF00|n); break; }
  case 0xE2: W(g, 0xFF00|g->r[rC], A); break; case 0xF2: A = R(g, 0xFF00|g->r[rC]); break;
  case 0xE8: case 0xF8: { uint8_t e = imm(g); int s = g->sp; tick(g); F = ((s & 15) + (e & 15) > 15 ? FH : 0) | ((s & 255) + e > 255 ? FC : 0);
    uint16_t r = s + (int8_t)e; if (op == 0xE8) { tick(g); g->sp = r; } else SETHL(r); break; }
  case 0xE9: g->pc = HL; break;
  case 0xEA: { uint16_t a = imm16(g); W(g, a, A); break; }
  case 0xFA: { uint16_t a = imm16(g); A = R(g, a); break; }
  case 0xF3: g->ime = 0; g->ei_delay = 0; break;
  case 0xFB: if (!g->ime) g->ei_delay = 1; break;
  case 0xF9: tick(g); g->sp = HL; break;
  default: g->locked = 1; break;                            // undefined opcodes hang the CPU
  }
}
void gb_run_until(GB *g, uint64_t t){ while (g->t < t) gb_step(g); }

// ------------------------------------------------------------------ reset
uint16_t gb_handoff_div = 0xABC8;   // DIV16 so that an access in M-cycle 0 sees ABCC (mooneye boot_div)
int gb_handoff_line0 = 60;          // an LY read in M-cycle 14 is the first to see line 0 (MOVIE_FORMAT.md)
void gb_reset(GB *g, const uint8_t *rom){
  memset(g, 0, sizeof *g); g->rom = rom;
  static const uint8_t r0[8] = { 0x00, 0x13, 0x00, 0xD8, 0x01, 0x4D, 0xB0, 0x01 };
  memcpy(g->r, r0, 8); g->sp = 0xFFFE; g->pc = 0x100; g->div_off = gb_handoff_div;
  g->iff = 1; g->p1sel = 0; g->lcdc = 0x91; g->bgp = 0xFC; g->obp0 = g->obp1 = 0xFF; g->dma_reg = 0xFF;
  g->ph = P_START; g->mode = 1; g->src1 = 1; g->cmp_valid = 1; g->cmp_ly = 0; g->ly = 0; g->line = 0;
  g->ppu_ev = gb_handoff_line0; g->line_t0 = gb_handoff_line0; stat_update(g);
  g->apu_on = 1; g->fs = (gb_handoff_div >> 13) & 7; g->apu_ev = 8192 - (gb_handoff_div & 8191);
  static const uint8_t a0[0x16] = { 0x80,0x80,0xF3,0xC1,0x87, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0x77,0xF3 };
  memcpy(g->ar, a0, sizeof a0); g->ch[0].on = g->ch[0].dac = 1; g->ch[0].freq = 0x7C1; g->ch[0].len = 64; g->ch[0].cnt = 4; g->ch[0].sw_t = 8;
  for (int c = 1; c < 4; c++) g->ch[c].cnt = 4;
  g->ch[3].lfsr = 0x7FFF;
  static const uint8_t reg[8] = { 0x3C,0x42,0xB9,0xA5,0xB9,0xA5,0x42,0x3C };
  if (rom) for (int i = 0; i < 48; i++) for (int h = 0; h < 2; h++) {
    int n = h ? rom[0x104+i] & 15 : rom[0x104+i] >> 4; uint8_t b = 0;
    for (int k = 0; k < 4; k++) if (n >> k & 1) b |= 3 << (2*k);
    int o = 0x10 + i*8 + h*4; g->vram[o] = g->vram[o+2] = b; }
  for (int i = 0; i < 8; i++) g->vram[0x190 + 2*i] = reg[i];
  for (int i = 0; i < 12; i++) { g->vram[0x1904+i] = 1+i; g->vram[0x1924+i] = 0x0D+i; }
  g->vram[0x1910] = 0x19;
}

// ------------------------------------------------------------------ canonical state
uint64_t fnv1a(const void *p, size_t n){ const uint8_t *b = p; uint64_t h = 0xcbf29ce484222325ull; while (n--) { h ^= *b++; h *= 0x100000001b3ull; } return h; }
static __thread struct { size_t off; const char *name; } nm[256]; static __thread int nn;
static void name_at(size_t off, const char *s){ if (nn < 256) { nm[nn].off = off; nm[nn].name = s; nn++; } }
const char *gb_canon_name(size_t off, size_t *rel){ int i = nn; while (i-- > 0) if (nm[i].off <= off) { *rel = off - nm[i].off; return nm[i].name; } *rel = off; return "?"; }
#define PUT(x) do{ name_at(n, #x); memcpy(out+n,&(x),sizeof(x)); n+=sizeof(x); }while(0)
#define PUTREL(x) do{ uint64_t _d = (x)==T_NEVER ? T_NEVER : (x)-g->t; name_at(n, #x); PUT(_d); }while(0)
size_t gb_canon(const GB *src, uint8_t *out, int part){
  static __thread GB c; c = *src; GB *g = &c; apu_sync(g); size_t n = 0; nn = 0;
  if (part & 1) {
    PUT(g->r); PUT(g->sp); PUT(g->pc); PUT(g->ime); PUT(g->ei_delay); PUT(g->halted); PUT(g->halt_bug); PUT(g->locked);
    uint16_t d = gb_div16(g); PUT(d); PUT(g->slow); PUT(g->ie); PUT(g->iff); PUT(g->tima); PUT(g->tma); PUT(g->tac); PUT(g->tima_st);
    PUT(g->sb); PUT(g->sc); PUT(g->sc_bits); PUT(g->p1sel); PUT(g->joy); PUT(g->joylines);
    PUT(g->dma_reg); PUT(g->dma_on); PUT(g->dma_idx); PUT(g->dma_delay); PUT(g->dma_src); PUT(g->dma_last);
    PUT(g->lcdc); PUT(g->stat_en); PUT(g->scy); PUT(g->scx); PUT(g->ly); PUT(g->lyc); PUT(g->bgp); PUT(g->obp0); PUT(g->obp1); PUT(g->wy); PUT(g->wx);
    PUT(g->mode); PUT(g->line); PUT(g->ph); PUT(g->cmp_valid); PUT(g->cmp_ly); PUT(g->coin); PUT(g->src0); PUT(g->src1); PUT(g->src2); PUT(g->statline);
    PUT(g->oam_rb); PUT(g->oam_wb); PUT(g->vram_rb); PUT(g->vram_wb); PUT(g->m3pen); PUTREL(g->ppu_ev); if (g->lcdc & 0x80) PUTREL(g->line_t0);
    PUT(g->ar); PUT(g->apu_on); PUT(g->fs); PUTREL(g->apu_ev);
    for (int i = 0; i < 4; i++) { PUT(g->ch[i].on); PUT(g->ch[i].len); PUT(g->ch[i].len_en); }   // visible through NR52
    PUT(g->ch[0].sw_en); PUT(g->ch[0].sw_t); PUT(g->ch[0].sw_shadow);
    PUT(g->vram); PUT(g->wram); PUT(g->oam); PUT(g->hram);
  }
  if (part & 2) for (int i = 0; i < 4; i++) { ApuCh *h = &g->ch[i]; PUT(h->dac); PUT(h->vol); PUT(h->env_t); PUT(h->freq); PUT(h->cnt); PUT(h->pos); PUT(h->lfsr); PUT(h->sw_neg_used); }
  return n;
}
uint64_t gb_hash(const GB *g, int part){ static __thread uint8_t buf[0x5000]; size_t n = gb_canon(g, buf, part); return fnv1a(buf, n); }
ApuCh gb_phase(const GB *g, int c){ static __thread GB t; t = *g; apu_sync(&t); return t.ch[c]; }
