// own small NES model: 6502 + PxROM (mapper 9) + enough picture unit for NMI / sprite 0
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <vector>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64; typedef int64_t i64;
struct Rom{ std::vector<u8> prg,chr; int nb; };
extern Rom rom;
bool loadrom(const char*);
struct Hook{ virtual void rd(u16 a,u16 pc,bool dummy){} virtual void wr(u16 a,u8 v,u16 pc){} virtual ~Hook(){} };
struct Nes{
  // state (plain, copyable)
  u8 ram[2048]; u8 wram[8192]; u8 vram[2048]; u8 oam[256]; u8 pal[32];
  u8 a,x,y,s,p; u16 pc; u8 bank; u8 chrb[4]; u8 latch[2]; u8 mirror;
  u8 ctrl,mask,stat,oamaddr,rbuf,wtog,fx; u16 v,t;
  u8 joy,joyshift,strobe;
  int dot,line; bool odd; bool nmiline,nmipend; i64 cyc; u64 frame; bool s0done; int s0dot,s0line; bool newframe;
  u8 ob;
  u8 jam;
  Hook*hk;
  int joyreads;
  void power(); void reset();
  void ppuclk(int dots); bool fast; u32 luck; int budget; int lk; void tick(){cyc++; if(fast){budget--;return;} ppu1();ppu1();ppu1();}
  bool ff(u8 b); // fast frame: NMI, then main code until it waits at $AF06
  void ppu1();
  void s0calc();
  u8 ppumem(u16 a); void ppuw(u16 a,u8 v);
  u8 chr(u16 a);
  u8 rdr(u16 a); void wrr(u16 a,u8 v);
  u8 rd(u16 a); void wr(u16 a,u8 v); u8 drd(u16 a);
  void step(); void nmi();
  u8 peekprg(u16 a){ return a<0xA000? rom.prg[(bank&(rom.nb-1))*8192+a-0x8000]: rom.prg[(rom.nb-3)*8192+a-0xA000]; }
  void runframe(u8 buttons); // until the next vblank start
  u16 ipc;
};
