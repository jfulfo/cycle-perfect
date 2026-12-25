// The parts of an NTSC NES that Tetris can observe, cycle by cycle.
// Time: CPU cycles are numbered from power-on (the first 8 are the reset sequence). When cycle n ends, dots up to 3n+2 of our
// dot count are over. `align` (-1, 0, 1, ...) moves the picture by whole dots; 0 is what Mesen 2 uses without randomisation.
#pragma once
#include "cpu.hpp"
#include <cstring>
#include <cstdio>
#include <cstdlib>
static u8 PRG[0x8000], CHR[0x4000];
static const u64 NEVER=~0ull;
enum { V_RENDERWRITE=1, V_RAMEXEC=2, V_JAM=4, V_OPENREAD=8, V_WRAM=16, V_LATEOAM=32, V_APUREAD=64 };
static const int DOTS=341, LINES=262;
static const u16 DMC_RATE[16]={428,380,340,320,286,254,226,214,190,160,142,128,106,84,72,54};

// optional log of written state (tools/inv.cpp)
#ifdef WLOG
static u32 W_ram[2048],W_vram[2048],W_pal[32],W_oam[256],W_apu[32],W_ppu[8],W_map[4];
#define LOGW(x) (x)++
#else
#define LOGW(x) (void)0
#endif
// optional counts of how often a hardware fact matters, and wrong versions of it (tools/facts.cpp)
#ifdef FACTS
static u64 FC_[16]; static int MUT; 
#define FACT(i) FC_[i]++
#define WRONG(i) (MUT==(i))
#else
#define FACT(i) (void)0
#define WRONG(i) false
#endif
#ifdef COLDCHECK
#define COLDR(a) if((a)<0x2000&&!WR[(a)&0x7FF]) COLD[(a)&0x7FF]++
#define COLDW(a) WR[(a)&0x7FF]=1
#else
#define COLDR(a) (void)0
#define COLDW(a) (void)0
#endif
struct Nes : Cpu<Nes> {
  // ---- machine state
  u8 ram[2048];
  u8 vram[2048], pal[32], oam[256];
  u8 ctrl,mask,vbl,oamaddr,fx,w,rbuf,ppudb; u16 v,t; u8 odd;
  u8 mctl,mchr0,mchr1,mprg,msh,mcnt; u64 mlast; u32 bank0,bank1;
  u8 strobe,sh1,sh2,pad;
  u8 apu[0x18]; u8 dmc_on; u16 dmc_left; u64 dmc_next;
  // ---- time
  u64 cyc;        // completed CPU cycles
  u64 fs;         // dot number of scanline 0, dot 0 of the current frame
  u64 ev; u8 evk; // next PPU event: cycle in which it becomes visible, and kind
  u64 nmi_at; u8 align;
  // ---- observation only (not machine state)
  u32 frame;      // PPU frames begun (counted at scanline 240)
  u32 viol; u16 lag_pc; u32 lag_n; u16 nmi_pc; u8 nmi_s; u64 nmi_cyc; u32 nmis; u16 viol_pc; u8 boundary; u64 vblclr_cyc; u32 slack; u64 idle0; u32 dmcs; u64 rti_cyc; u32 lost;

  inline u16 brkvec(){ return nmi_at<=cyc-2 ? 0xFFFA : 0xFFFE; }
  static inline u64 vis(u64 d){ return d/3; } // first cycle n with 3n+2 >= d, i.e. the dot is over when cycle n ends
  void set_ev(){ // events in order: 0 scanline 240 start (input change), 1 vblank set, 2 vblank clear, 3 frame end
    static const int at[4]={240*341,241*341+1,261*341+1,261*341+339};
    ev=vis(fs+at[evk]); }
  void do_ev(){
    switch(evk){
      case 0: boundary=1; frame++; break;
      case 1: vbl=1; if(mask&0x18) end_v(); if(ctrl&0x80) nmi_at=ev; break;
      case 2: vbl=0; vblclr_cyc=ev; break;
      case 3: fs+=DOTS*LINES; if(odd&&(mask&0x18)&&!WRONG(2)){ fs--; FACT(2); } odd^=1; break;
    }
    evk=(evk+1)&3; set_ev();
  }
  void end_v(){ // the PPU address after a rendered picture
    u16 a=(t&0x7BE0);
    for(int i=0;i<240;i++){ if((a&0x7000)!=0x7000) a+=0x1000; else { a&=~0x7000; int y_=(a&0x3E0)>>5; if(y_==29){y_=0;a^=0x800;} else if(y_==31) y_=0; else y_++; a=(a&~0x3E0)|y_<<5; } }
    a|=t&0x41F; for(int i=0;i<2;i++){ if((a&31)==31){a&=~31;a^=0x400;} else a++; }
    v=a;
  }
  inline void sync(u64 n){ while(ev<=n) do_ev(); }
  bool rendering_now(){ return (mask&0x18) && !(evk==2) ; } // evk==2: inside vblank
  void bad(u32 f){ if(!(viol&f)){ viol|=f; viol_pc=pc; } }

  inline u8 rd(u16 a_){ cyc++; if(a_<0x2000&&(a_&0x7FF)>=0x755) FACT(13); COLDR(a_); if(a_<0x2000) return ram[a_&0x7FF]; if(a_>=0x8000) return PRG[(a_&0x4000?bank1:bank0)|(a_&0x3FFF)]; return iord(a_); }
  inline void wr(u16 a_,u8 d){ cyc++; if(a_<0x2000){ LOGW(W_ram[a_&0x7FF]); if((a_&0x7FF)>=0x755) FACT(14); COLDW(a_); ram[a_&0x7FF]=d; return; } iowr(a_,d); }
  u16 ntaddr(u16 a_){ int n=(a_>>10)&3; switch(mctl&3){ case 0:n=0;break; case 1:n=1;break; case 2:n&=1;break; default:n>>=1; } return n<<10|(a_&0x3FF); }
  u8 ppurd(u16 a_){ a_&=0x3FFF; if(a_<0x2000) return CHR[(chrofs(a_>>12)|(a_&0xFFF))&0x3FFF]; return vram[ntaddr(a_)]; }
  u32 chrofs(int half){ if(mctl&0x10) return (half?mchr1:mchr0)<<12; return ((mchr0&~1)|half)<<12; }
  static u8 palidx(u16 a_){ a_&=31; if((a_&0x13)==0x10) a_&=15; return a_; }
  u8 iord(u16 a_){
    u64 n=cyc-1;
    if(a_<0x4000){ switch(a_&7){
      case 2: { sync(n-1); if(evk==1&&ev==n&&(fs+241*341+1)%3==2){ if(mask&0x18) end_v(); evk=2; set_ev(); } // read one dot too early: the flag never sets this frame
          sync(n); u8 r=(vbl<<7)|(ppudb&31); FACT(4); if(vbl) FACT(5); if(nmi_at!=NEVER&&nmi_at>=n) FACT(6); if(nmi_at!=NEVER&&nmi_at>=n) nmi_at=NEVER;
          if(!WRONG(5)) vbl=0; w=0; ppudb=r; return r; }
      case 4: sync(n); ppudb=oam[oamaddr]; return ppudb;
      case 7: { sync(n); if(rendering_now()) bad(V_RENDERWRITE); u8 r=rbuf; u16 q=v&0x3FFF; if(q>=0x3F00){ r=(pal[palidx(q)]&0x3F)|(ppudb&0xC0); rbuf=vram[ntaddr(q)]; } else rbuf=ppurd(q); v=(v+((ctrl&4)?32:1))&0x7FFF; ppudb=r; return r; }
      default: return ppudb; } }
    if(a_==0x4015) bad(V_APUREAD); if(a_==0x4016){ u8 r; if(strobe) r=pad>>7; else { r=sh1>>7; sh1=sh1<<1|1; } return 0x40|r; }
    if(a_==0x4017){ u8 r; if(strobe) r=0; else { r=sh2>>7; sh2=sh2<<1|1; } return 0x40|r; }
    if(a_<0x4000||a_>0x4017) bad(V_OPENREAD); return a_>>8;
  }
  void iowr(u16 a_,u8 d){
    u64 n=cyc-1;
    if(a_>=0x8000){ bool consec=(mlast+1==n)&&!WRONG(7); mlast=n; if(consec) FACT(7);
      if(consec) return;
      if(d&0x80){ msh=0; mcnt=0; mctl|=0x0C; banks(); return; }
      msh|=(d&1)<<mcnt; if(++mcnt==5){ LOGW(W_map[(a_>>13)&3]); switch((a_>>13)&3){ case 0:mctl=msh;break; case 1:mchr0=msh;break; case 2:mchr1=msh;break; default:mprg=msh; } msh=0; mcnt=0; banks(); }
      return; }
    if(a_<0x4000){ sync(n); LOGW(W_ppu[a_&7]); ppudb=d; if(__builtin_expect(n<warm,0)){ int q=a_&7; if(q<2||q==5||q==6){ lost++; return; } } switch(a_&7){
      case 0: { bool was=ctrl&0x80; ctrl=d; t=(t&~0xC00)|(d&3)<<10; if(!was&&(d&0x80)&&vbl){ nmi_at=n; FACT(11); } if(was&&!(d&0x80)&&nmi_at!=NEVER&&nmi_at>=n){ nmi_at=NEVER; FACT(12); } } break;
      case 1: mask=d; break;
      case 3: oamaddr=d; if(rendering_now()) bad(V_LATEOAM); break;
      case 4: if(rendering_now()) bad(V_LATEOAM); else oam[oamaddr++]=d; break;
      case 5: if(!w){ fx=d&7; t=(t&~31)|d>>3; } else t=(t&~0x73E0)|(d&7)<<12|(d&0xF8)<<2; w^=1; break;
      case 6: if(!w) t=(t&0xFF)|(d&0x3F)<<8; else { t=(t&0xFF00)|d; v=t; if(rendering_now()) bad(V_RENDERWRITE); } w^=1; break;
      case 7: { if(rendering_now()) bad(V_RENDERWRITE); u16 q=v&0x3FFF; if(q>=0x3F00){ LOGW(W_pal[palidx(q)]); pal[palidx(q)]=d&0x3F; } else if(q>=0x2000){ LOGW(W_vram[ntaddr(q)]); vram[ntaddr(q)]=d; } v=(v+((ctrl&4)?32:1))&0x7FFF; } break; }
      return; }
    if(a_==0x4014){ sync(n); if(rendering_now()) bad(V_LATEOAM);
      FACT(0); if(rendering_now()) FACT(8); if(oamaddr) FACT(9); if(d!=2) FACT(10); cyc++; if(!((cyc^parx)&1)&&!WRONG(1)){ cyc++; FACT(1); } // halt, then line up with a read ("get") cycle; same convention as Mesen
      for(int i=0;i<256;i++) LOGW(W_oam[i]); for(int i=0;i<256;i++) oam[(oamaddr+i)&255]= d<0x20 ? ram[((d<<8)|i)&0x7FF] : 0;
      cyc+=512; sync(cyc-1); if(rendering_now()) bad(V_LATEOAM); return; }
    if(a_==0x4016){ apu[0x16]=d; if(strobe&&!(d&1)){ sh1=pad; sh2=0; } strobe=d&1; return; }
    if(a_<0x4018){ LOGW(W_apu[a_&31]); apu[a_&31]=d;
      if(a_==0x4015){ if(d&16){ if(!dmc_left){ dmc_left=apu[0x13]*16+1; dmc_next=n+3; dmc_on=1; } } else dmc_left=0; }
      return; }
    bad(V_WRAM);
  }
  void banks(){ if(!(mctl&8)){ bank0=0; bank1=0x4000; } else if(!(mctl&4)){ bank0=0; bank1=(mprg&1)<<14; } else { bank0=(mprg&1)<<14; bank1=0x4000; } }
  void dmc(){ // sample byte fetch: the CPU loses about 4 cycles
    if(dmc_left){ cyc+=4; dmc_left--; dmcs++; if(!dmc_left&&(apu[0x10]&0x40)) dmc_left=apu[0x13]*16+1; dmc_next+=DMC_RATE[apu[0x10]&15]*8; }
    if(!dmc_left) dmc_on=0; }

  void power(u8 fill,u8 al){ memset((void*)this,0,sizeof *this); memset(ram,fill,2048); align=al; p=FI|FU; s=0xFD; mlast=NEVER-5; mctl=0x0C; banks();
    nmi_at=NEVER; dmc_next=NEVER; fs=(u64)((i8)al-2); evk=0; set_ev(); cyc=6; u8 l=rd(0xFFFC); pc=l|rd(0xFFFD)<<8; }

  static int parx; // 1: the other parity of sprite-copy cycles (a real console starts with either)
  static u64 warm; // writes to $2000/1/5/6 before this cycle are lost (nesdev: about 29,658); 0 = never
  static int brq; // 1: a taken branch that stays in its page delays the NMI too (nesdev's description); 0: only the IRQ (Mesen 2.1.1)
  static u16 waits[4]; static int nwaits; // addresses of the "wait for NMI" loops in the ROM
  static void findwaits(){ nwaits=0; for(int i=0;i<0x7FFC&&nwaits<4;i++) if(PRG[i]==0xA5&&PRG[i+1]==0x33&&PRG[i+2]==0xF0&&PRG[i+3]==0xFC) waits[nwaits++]=0x8000+i; }
  static inline bool inwait(u16 q){ for(int i=0;i<nwaits;i++) if((u16)(q-waits[i])<4) return true; return false; }

  inline void one(){ // one instruction, or the start of an NMI
    if(__builtin_expect(nmi_at<=cyc-2-(early&brq)-WRONG(3),0)){ nmi_at=NEVER; nmi_pc=pc; nmi_s=s; nmi_cyc=cyc; nmis++; if(!inwait(pc)){ lag_pc=pc; lag_n++; slack=0; } else slack=(u32)(cyc-idle0); early=0; nmi(0xFFFA); return; }
    u16 pc0=pc; step(); if(__builtin_expect(inwait(pc)&&!inwait(pc0),0)) idle0=cyc;
    if(__builtin_expect(pc<0x8000,0)) bad(V_RAMEXEC);
    if(__builtin_expect(jam,0)){ bad(V_JAM); cyc++; }
    if(__builtin_expect(cyc>ev,0)) sync(cyc-1);
    if(__builtin_expect(dmc_on,0)) while(dmc_on&&cyc>dmc_next) dmc();
  }
  inline void skipidle(){ // fast-forward whole 6-cycle turns of a wait loop that cannot see a change
    if(a==0&&(p&FZ)&&!(p&FN)&&ram[0x33]==0&&nmi_at==NEVER&&!dmc_on)
      for(int i=0;i<nwaits;i++) if(pc==waits[i]){ if(ev>cyc+20) cyc+=(ev-cyc-14)/6*6; return; } }
  // Run one PPU frame: from one start of scanline 240 to the next, with these buttons held.
  void frame_run(u8 buttons){ pad=buttons; boundary=0; while(!boundary){ one(); skipidle(); } }
};
int Nes::parx=0; u64 Nes::warm=0; u16 Nes::waits[4]; int Nes::nwaits; int Nes::brq=1;
static bool load_rom(const char*fn){ FILE*f=fopen(fn,"rb"); if(!f) return false; u8 h[16]; bool ok=fread(h,1,16,f)==16&&!memcmp(h,"NES\x1a",4)&&h[4]==2&&h[5]==2&&fread(PRG,1,0x8000,f)==0x8000&&fread(CHR,1,0x4000,f)==0x4000; fclose(f); Nes::findwaits(); return ok; }
