// The parts of an NTSC NES with an MMC2 cartridge that Punch-Out!! can observe, cycle by cycle.
// Derived from the NES Tetris emulator of this project (cpu.hpp unchanged). New: MMC2, sprite-0 hit.
// Time: CPU cycles are numbered from power-on (the first 8 are the reset sequence).
#pragma once
#include "cpu.hpp"
#include <cstring>
#include <cstdio>
#include <cstdlib>
static u8 PRG[0x20000], CHR[0x20000];
static const u64 NEVER=~0ull;
enum { V_RENDERWRITE=1, V_RAMEXEC=2, V_JAM=4, V_OPENREAD=8, V_WRAM=16, V_LATEOAM=32, V_APUREAD=64, V_MIDSPLIT=128, V_LATCH=256, V_CHRREAD=512, V_DMC=1024 };
static const u16 DMC_RATE[16]={428,380,340,320,286,254,226,214,190,160,142,128,106,84,72,54};
static const int DOTS=341, LINES=262;

#ifdef NESTRACE
static void NW(int a,int pc,int prg,int d);
#endif
struct Nes : Cpu<Nes> {
  // ---- machine state
  u8 ram[2048];
  u8 vram[2048], pal[32], oam[256];
  u8 ctrl,mask,vbl,hit,oamaddr,fx,w,rbuf,ppudb; u16 v,t; u8 odd;
  u8 prg, chrFD0,chrFE0,chrFD1,chrFE1, mir;
  u8 strobe,sh1,sh2,pad,pad2;
  u8 apu[0x18]; u8 dmc_on; u16 dmc_left; u64 dmc_next;
  // ---- time
  u64 cyc;        // completed CPU cycles
  u64 fs;         // dot number of scanline 0, dot 0 of the current frame
  u64 ev; u8 evk; // next PPU event: cycle in which it becomes visible, and kind
  u64 nmi_at; u8 align;
  u64 hit_at;     // cycle at which the sprite-0 flag rises in this frame (NEVER: not)
  // ---- observation only (not machine state)
  u32 frame; u32 viol; u16 viol_pc; u8 boundary; u16 nmi_pc; u8 nmi_s; u64 nmi_cyc; u32 nmis; int hitdot; u32 lagn; u64 pollend; u16 nmi_ext;
  const u8* pb;   // mapped 8K bank

  inline u16 brkvec(){ return nmi_at<=cyc-2 ? 0xFFFA : 0xFFFE; }
  static inline u64 vis(u64 d){ return d/3; }
  void set_ev(){ static const int at[4]={240*341,241*341+1,261*341+1,261*341+339}; ev=vis(fs+at[evk]); }
  void do_ev(){
    switch(evk){
      case 0: boundary=1; frame++; break;
      case 1: vbl=1; if(ctrl&0x80) nmi_at=ev; break;
      case 2: vbl=0; hit=0; hit_at=NEVER; break;
      case 3: fs+=DOTS*LINES; if(odd&&(mask&0x18)) fs--; odd^=1; predict(); break;
    }
    evk=(evk+1)&3; set_ev();
  }
  inline void sync(u64 n){ while(ev<=n) do_ev(); if(hit_at<=n){ hit=1; hit_at=NEVER; } }
  bool rendering_now(){ return (mask&0x18) && !(evk==2); }
  void bad(u32 f){ if(!(viol&f)){ viol|=f; viol_pc=pc; } }

  // ---- sprite-0 hit: fetch the picture line by line with the registers of the frame's start, up to the hit
  u16 ntaddr(u16 a_){ int n=(a_>>10)&3; if(mir&1) n>>=1; else n&=1; return n<<10|(a_&0x3FF); }
  struct Latch { int l[2]; }; // -1 unknown, 0 FD, 1 FE
  int chrget(Latch&L,u16 a_){ // returns byte, or -1 if the latch is not known
    int h=(a_>>12)&1; int r=L.l[h]; u32 o=a_&0xFFF; int res;
    u8 bFD=h?chrFD1:chrFD0, bFE=h?chrFE1:chrFE0;
    if(r<0) res= (bFD==bFE)? CHR[(bFD&31)<<12|o] : -1; else res=CHR[((r?bFE:bFD)&31)<<12|o];
    if(h){ if((a_&0xFF8)==0xFD8) L.l[1]=0; else if((a_&0xFF8)==0xFE8) L.l[1]=1; }
    else { if(a_==0xFD8) L.l[0]=0; else if(a_==0xFE8) L.l[0]=1; }
    return res; }
  u64 hitframe(){ // dot (from fs) at which the flag is set, or NEVER
    hitdot=-1;
    if((mask&0x18)!=0x18) return NEVER;
    int H=(ctrl&0x20)?16:8, y0=oam[0]+1, x0=oam[3]; if(y0>239) return NEVER;
    Latch L={{-1,-1}}; int bgb=(ctrl&0x10)?0x1000:0, spb=(ctrl&8)?0x1000:0;
    u16 va=(t&0x7BE0);
    for(int ln=0; ln<y0+H && ln<240; ln++){
      u16 a=va|(t&0x41F); int fy=(va>>12)&7; int lo[34],hi[34];
      for(int i=0;i<34;i++){ u8 nt=vram[ntaddr(0x2000|(a&0xFFF))]; u16 p=bgb|nt<<4|fy; lo[i]=chrget(L,p); hi[i]=chrget(L,p|8); if((a&31)==31) a=(a&~31)^0x400; else a++; }
      if(ln>=y0){ // sprite 0 is on this line
        int r=ln-y0; u8 at=oam[2], tl=oam[1]; if(at&0x80) r=H-1-r; u32 sa= H==16 ? ((tl&1)<<12|(tl&0xFE)<<4|((r&8)<<1)|(r&7)) : (spb|tl<<4|r);
        // sprite 0 is fetched first on the line before; its bank depends on the latch before that fetch: recorded below
        int sl=s0lo, sh_=s0hi; (void)sa;
        if(x0<255) for(int i=0;i<8;i++){ int x_=x0+i; if(x_>254) break; if(x_<8&&(mask&6)!=6) continue; int b= (at&0x40)? i : 7-i;
          if(sl<0||sh_<0){ bad(V_LATCH); return NEVER; }
          if(!(((sl|sh_)>>b)&1)) continue;
          int bx=x_+fx, k=bx>>3, bb=7-(bx&7); if(lo[k]<0||hi[k]<0){ bad(V_LATCH); return NEVER; }
          if(((lo[k]|hi[k])>>bb)&1){ hitdot=ln*341+x_+1; return hitdot; } } }
      // sprite fetches for the next line
      int n=0; bool first=true;
      for(int i=0;i<64&&n<8;i++){ int r=ln-oam[4*i]; if(r<0||r>=H) continue; u8 tl=oam[4*i+1],at=oam[4*i+2]; if(at&0x80) r=H-1-r;
        u16 p= H==16 ? ((tl&1)<<12|(tl&0xFE)<<4|((r&8)<<1)|(r&7)) : (spb|tl<<4|r); int l_=chrget(L,p), h_=chrget(L,p|8); if(i==0){ s0lo=l_; s0hi=h_; } n++; (void)first; }
      for(;n<8;n++){ u16 p= H==16? 0x1FE0 : (spb|0xFF0); chrget(L,p); chrget(L,p|8); }
      // next line
      if((va&0x7000)!=0x7000) va+=0x1000; else { va&=~0x7000; int y_=(va&0x3E0)>>5; if(y_==29){y_=0;va^=0x800;} else if(y_==31) y_=0; else y_++; va=(va&~0x3E0)|y_<<5; }
    }
    return NEVER;
  }
  int s0lo,s0hi;
  static int fixhit; // >=0: take this dot for granted (fast mode)
  void predict(){ hit_at=NEVER; if(!(mask&0x18)) return; u64 d= fixhit>=0&&(mask&0x18)==0x18 ? (hitdot=fixhit) : hitframe(); if(d!=NEVER) hit_at=vis(fs+d); }

  inline u8 rd(u16 a_){ cyc++; if(a_<0x2000) return ram[a_&0x7FF]; if(a_>=0xA000) return PRG[0x10000+a_]; if(a_>=0x8000) return pb[a_-0x8000]; return iord(a_); }
  inline void wr(u16 a_,u8 d){ cyc++; if(a_<0x2000){
#ifdef NESTRACE
    NW(a_&0x7FF,pc,prg,d);
#endif
    ram[a_&0x7FF]=d; return; } iowr(a_,d); }
  static u8 palidx(u16 a_){ a_&=31; if((a_&0x13)==0x10) a_&=15; return a_; }
  u8 iord(u16 a_){
    u64 n=cyc-1;
    if(a_<0x4000){ switch(a_&7){
      case 2: { sync(n-1); if(evk==1&&ev==n&&(fs+241*341+1)%3==2){ evk=2; set_ev(); } // read one dot too early: the flag never sets this frame
          sync(n); u8 r=(vbl<<7)|(hit<<6)|(ppudb&31); if(nmi_at!=NEVER&&nmi_at>=n) nmi_at=NEVER; vbl=0; w=0; ppudb=r; return r; }
      case 4: sync(n); ppudb=oam[oamaddr]; return ppudb;
      case 7: { sync(n); if(rendering_now()) bad(V_RENDERWRITE); u8 r=rbuf; u16 q=v&0x3FFF; if(q<0x2000) bad(V_CHRREAD); if(q>=0x3F00){ r=(pal[palidx(q)]&0x3F)|(ppudb&0xC0); } rbuf=vram[ntaddr(q)]; v=(v+((ctrl&4)?32:1))&0x7FFF; ppudb=r; return r; }
      default: return ppudb; } }
    if(a_==0x4015){ bad(V_APUREAD); return 0; }
    if(a_==0x4016){ u8 r; if(strobe) r=pad>>7; else { r=sh1>>7; sh1=sh1<<1|1; } return 0x40|r; }
    if(a_==0x4017){ u8 r; if(strobe) r=pad2>>7; else { r=sh2>>7; sh2=sh2<<1|1; } return 0x40|r; }
    bad(V_OPENREAD); return a_>>8;
  }
  void midwrite(u64 n){ if(hit_at!=NEVER&&hit_at>n&&rendering_now()&&evk!=3) bad(V_MIDSPLIT); }
  void setprg(){ pb=PRG+((prg&15)<<13); }
  void iowr(u16 a_,u8 d){
    u64 n=cyc-1;
    if(a_>=0x8000){ if(a_>=0xA000){ if(a_>=0xB000){ sync(n); midwrite(n); } switch(a_>>12){ case 0xA: prg=d&15; setprg(); break; case 0xB: chrFD0=d&31; break; case 0xC: chrFE0=d&31; break; case 0xD: chrFD1=d&31; break; case 0xE: chrFE1=d&31; break; default: mir=d&1; } } return; }
    if(a_<0x4000){ sync(n); ppudb=d; switch(a_&7){
      case 0: { midwrite(n); bool was=ctrl&0x80; ctrl=d; t=(t&~0xC00)|(d&3)<<10; if(!was&&(d&0x80)&&vbl) nmi_at=n; if(was&&!(d&0x80)&&nmi_at!=NEVER&&nmi_at>=n) nmi_at=NEVER; } break;
      case 1: midwrite(n); mask=d; break;
      case 3: oamaddr=d; if(rendering_now()) bad(V_LATEOAM); break;
      case 4: if(rendering_now()) bad(V_LATEOAM); else oam[oamaddr++]=d; break;
      case 5: midwrite(n); if(!w){ fx=d&7; t=(t&~31)|d>>3; } else t=(t&~0x73E0)|(d&7)<<12|(d&0xF8)<<2; w^=1; break;
      case 6: midwrite(n); if(!w) t=(t&0xFF)|(d&0x3F)<<8; else { t=(t&0xFF00)|d; v=t; if(rendering_now()) bad(V_RENDERWRITE); } w^=1; break;
      case 7: { if(rendering_now()) bad(V_RENDERWRITE); u16 q=v&0x3FFF; if(q>=0x3F00) pal[palidx(q)]=d&0x3F; else if(q>=0x2000) vram[ntaddr(q)]=d; v=(v+((ctrl&4)?32:1))&0x7FFF; } break; }
      return; }
    if(a_==0x4014){ sync(n); if(rendering_now()) bad(V_LATEOAM);
      cyc++; if(!((cyc^parx)&1)) cyc++;
      for(int i=0;i<256;i++) oam[(oamaddr+i)&255]= d<0x20 ? ram[((d<<8)|i)&0x7FF] : 0;
      cyc+=512; sync(cyc-1); if(rendering_now()) bad(V_LATEOAM); return; }
    if(a_==0x4016){ apu[0x16]=d; if(strobe&&!(d&1)){ sh1=pad; sh2=pad2; } strobe=d&1; return; }
    if(a_<0x4018){ apu[a_&31]=d; if(a_==0x4015){ if(d&16){ if(!dmc_left){ bad(V_DMC); dmc_left=apu[0x13]*16+1; dmc_next=n+3; dmc_on=1; } } else dmc_left=0; } return; }
    bad(V_WRAM);
  }
  void power(u8 fill,u8 al){ memset((void*)this,0,sizeof *this); memset(ram,fill,2048); align=al; p=FI|FU; s=0xFD; setprg(); hit_at=NEVER;
    nmi_at=NEVER; dmc_next=NEVER; fs=(u64)((i8)al-2); evk=0; set_ev(); cyc=6; u8 l=rd(0xFFFC); pc=l|rd(0xFFFD)<<8; }
  static int parx, brq;

  inline void one(){ // one instruction, or the start of an NMI
    if(__builtin_expect(nmi_at<=cyc-2-(early&brq),0)){ nmi_at=NEVER; nmi_pc=pc; nmi_s=s; nmi_cyc=cyc; nmis++; early=0; nmi(0xFFFA); if(hook) hook(*this); return; }
    step();
    if(__builtin_expect(pc<0x8000,0)) bad(V_RAMEXEC);
    if(__builtin_expect(jam,0)){ bad(V_JAM); cyc++; }
    if(__builtin_expect(cyc>ev,0)) sync(cyc-1);
    if(__builtin_expect(dmc_on,0)) while(dmc_on&&cyc>dmc_next) dmc();
  }
  void dmc(){ // sample byte fetch: the CPU loses about 4 cycles
    if(dmc_left){ cyc+=4; dmc_left--; dmcs++; if(!dmc_left&&(apu[0x10]&0x40)) dmc_left=apu[0x13]*16+1; dmc_next+=DMC_RATE[apu[0x10]&15]*8; }
    if(!dmc_left) dmc_on=0; }
  u32 dmcs;
  static void (*hook)(Nes&);
  inline void skipidle(){ // whole 6-cycle turns of LDA $1F / BNE that cannot see a change
    if(pc==0xAF06&&ram[0x1F]&&a==ram[0x1F]&&nmi_at==NEVER&&!dmc_on&&!(p&FZ)&&((p^a)&0x80)==0){ if(ev>cyc+20) cyc+=(ev-cyc-14)/6*6; } }
  void frame_run(u8 b1,u8 b2=0){ pad=b1; pad2=b2; boundary=0; while(!boundary){ one(); skipidle(); } }
  void fix(){ setprg(); } // after copying between processes
};
int Nes::parx=0; int Nes::brq=0; int Nes::fixhit=-1; void (*Nes::hook)(Nes&)=nullptr;
static bool load_rom(const char*fn){ FILE*f=fopen(fn,"rb"); if(!f) return false; u8 h[16]; bool ok=fread(h,1,16,f)==16&&!memcmp(h,"NES\x1a",4)&&h[4]==8&&h[5]==16&&fread(PRG,1,0x20000,f)==0x20000&&fread(CHR,1,0x20000,f)==0x20000; fclose(f); return ok; }
static const char* ROMFILE="../roms/punchout.nes" /* programs are started in the project folder */;
