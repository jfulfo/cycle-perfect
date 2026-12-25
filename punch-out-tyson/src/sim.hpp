// The fight without picture and time: one frame = one run of the interrupt handler on the 2 KB of RAM.
// Valid while (a) every handler run ends before the next interrupt and (b) the main program sits in its wait loop
// (tools/simcheck.cpp compares it with the full emulator).
#pragma once
#include "nes.hpp"
struct Sim : Cpu<Sim> {
  u8 ram[2048]; u8 prg; const u8* pb; u8 strobe,sh1,pad,tog; u32 bad; u16 badpc; u32 ins;
  static u8 stub[0x10000]; // 1: return at once (fixed bank); bank-switched: bit (2<<..)
  static bool lean;        // leave out sound and drawing
  inline u16 brkvec(){ return 0xFFFE; }
  inline u8 rd(u16 a_){ if(a_<0x2000) return ram[a_&0x7FF]; if(a_>=0xA000) return PRG[0x10000+a_]; if(a_>=0x8000) return pb[a_-0x8000]; return iord(a_); }
  inline void wr(u16 a_,u8 d){ if(a_<0x2000){ ram[a_&0x7FF]=d; return; } if((a_>>12)==0xA){ prg=d&15; pb=PRG+(prg<<13); return; } if(a_==0x4016){ if(strobe&&!(d&1)) sh1=pad; strobe=d&1; } }
  u8 iord(u16 a_){ if(a_==0x2002){ tog^=0x40; return tog; } if(a_==0x4016){ u8 r=sh1>>7; sh1=sh1<<1|1; return 0x40|r; } if(a_==0x4017) return 0x40; return 0; }
  void from(const Nes&n){ memcpy(ram,n.ram,2048); s=n.s; p=n.p; a=n.a; x=n.x; y=n.y; pc=0xAF06; prg=n.prg; pb=PRG+(prg<<13); strobe=0; tog=0x40; bad=0; jam=0; }
  // one frame; the program counter must be in the wait loop. false: something else happened
  bool frame(u8 b){ pad=b; u8 s0=s; tog=0x40; nmi(0xFFFA); for(;;){
      if(__builtin_expect(stub[pc],0)&&lean){ if(stub[pc]==1||(stub[pc]==2&&prg==8)){ u8 l=pop(),h=pop(); pc=(l|h<<8)+1; continue; } }
      u8 op=0; if(pc>=0xA6D0) op=PRG[0x10000+pc]; step(); ins++; if(op==0x40&&s==s0) break; if(jam||pc<0x8000){ bad=1; badpc=pc; return false; } if(ins>4000000){ bad=2; badpc=pc; return false; } }
    ins_last=ins; ins=0;
    // the wait loop: LDA $1F / BNE; when it is left the main program runs on (until the next wait)
    if(ram[0x1F]==0||pc!=0xAF06){ int k=0; while(!(pc==0xAF06&&ram[0x1F]!=0)){ step(); if(++k>200000||jam){ bad=3; badpc=pc; return false; } } mainrun=k; } else mainrun=0;
    return true; }
  u32 ins_last,mainrun;
  static void init(){ stub[0xC890]=1; stub[0xC24A]=1; stub[0x8000]=2; stub[0xAF0B]=1; stub[0xC041]=stub[0xC079]=stub[0xC09D]=stub[0xC0BB]=stub[0xC0E0]=1; }
};
u8 Sim::stub[0x10000]; bool Sim::lean=false;
