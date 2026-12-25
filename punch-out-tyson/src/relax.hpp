// The fight with free luck and free button edges (a superset of everything a player can do).
// Luck: every random decision may come out either way that its probability allows.
// Buttons: in each frame the "just pressed" marks may be anything (no need to release and hold a button first).
// Therefore a shortest time found by exhausting this model is a lower bound for the real game.
#pragma once
#include "nes.hpp"
#include <vector>
// intents: what the button bytes $D2-$D9 look like in this frame
struct Intent { u8 d2; bool d3; bool a,b,start; const char*name; };
static const Intent INT[]={
  {0,0,0,0,0,"-"}, {0,0,1,0,0,"A"}, {8,0,1,0,0,"^A"}, {0,0,0,1,0,"B"}, {8,0,0,1,0,"^B"}, {0,0,0,0,1,"S"},
  {1,1,0,0,0,"R"}, {2,1,0,0,0,"L"}, {4,1,0,0,0,"D"}, {8,1,0,0,0,"U"}, {1,0,0,0,0,"r"}, {2,0,0,0,0,"l"}, {4,0,0,0,0,"d"}, {8,0,0,0,0,"u"},
  {9,1,0,0,0,"UR"}, {10,1,0,0,0,"UL"}, {12,1,0,0,0,"UD"}, {8,0,0,0,1,"^S"}, {9,0,0,0,0,"ur"}, {10,0,0,0,0,"ul"}, {12,0,0,0,0,"ud"},
  {0,0,0,0,0,"held"} }; // the last one only in counts: A or B still held, not newly pressed ($B502) // Up together with another button: tools/inputtest.cpp
static const int NINTC=sizeof INT/sizeof INT[0], NINT=NINTC-1; // NINTC: in counts
#ifdef RXTRACE
void (*RH)(u16,u16); void (*WH)(u16);
#define RXR(a) if(RH&&(a)<0x2000) RH(a,pc)
#define RXW(a) if(WH&&(a)<0x2000) WH(a)
#else
#define RXR(a) (void)0
#define RXW(a) (void)0
#endif
#ifdef COVER
static u8 COV[0x20000]; // program bytes that were executed as the start of an instruction
#endif
#ifdef GENRX
#include <set>
static std::set<int>*SEEN=0; // tools/genrx.cpp
#endif
#ifdef FASTRX
struct Rx; static void fast_rx(Rx&m); // src/fastrx.hpp
#endif
struct Rx : Cpu<Rx> {
  bool plain=false; // true: without the fast core, also in a fast build
  u8 ram[2048]; u8 prg; const u8* pb; u8 tog; u32 bad; u16 badpc; u32 ins;
  const Intent* it; u32 luck; int nluck; u8 lk[24]; int usedluck; // luck: list of decisions, usedluck: how many were asked for
  u8 opt[24];   // number of outcomes at each decision
  static u8 hook[0x10000];
  inline u16 brkvec(){ return 0xFFFE; }
  u8 touched; // button bytes read in this frame
  inline u8 rd(u16 a_){ RXR(a_); if((u16)(a_-0xD0)<10) touched|=1; if(a_<0x2000) return ram[a_&0x7FF]; if(a_>=0xA000) return PRG[0x10000+a_]; if(a_>=0x8000) return pb[a_-0x8000]; if(a_==0x2002){ tog^=0x40; return tog; } return 0x40; }
  inline void wr(u16 a_,u8 d){ RXW(a_); if(a_<0x2000){ ram[a_&0x7FF]=d; return; } if((a_>>12)==0xA){ prg=d&15; pb=PRG+(prg<<13); } }
  void ret(){ u8 l=pop(),h=pop(); pc=(l|h<<8)+1; }
  int ask(int n){ if(n==1) return 0; int i=usedluck++; if(i>=24){ bad=9; return 0; } opt[i]=n; return i<nluck? lk[i] : 0; }
  void prob(u8 mask){ // carry = (p > random&mask), p==mask: always
    u8 q=a; bool can1=q>0, can0=q!=mask; bool r= can1&&can0 ? ask(2)==0 : can1; if(r) p|=FC; else p&=~FC; ret(); }
  bool hk(){ switch(hook[pc]){
      case 1: ret(); return true;                       // drawing, colours, crowd
      case 2: if(prg==8){ ret(); return true; } return false; // sound
      case 3: if(prg==7&&pc!=0xAF8D){ if(pc==0x86D0&&oldbug!=1) memset(ram+0x3E0,0,7); /* score: the order is taken */ ret(); return true; } return pc==0xAF8D? (ret(),true) : false;
      case 4: { u8*r=ram; if(OV){ r[0xD0]=OV[0]|(OV[2]?0x80:0)|(OV[4]?0x40:0)|(OV[6]?0x10:0); memcpy(r+0xD2,OV,10); r[0xD0]|=OV[8]; touched=0; ret(); return true; } r[0xD0]=it->d2|(it->a?0x80:0)|(it->b?0x40:0)|(it->start?0x10:0); // AFBD
          r[0xD2]=it->d2; r[0xD3]= it->d2? (it->d3?0x81:0x01):0; r[0xD4]=it->a?0x80:0; r[0xD5]=it->a?0x81:0; r[0xD6]=it->b?0x40:0; r[0xD7]=it->b?0x81:0; r[0xD8]=it->start?0x10:0; r[0xD9]=it->start?0x81:0; r[0xDA]=r[0xDB]=0; if(it==&INT[NINTC-1]){ r[0xD0]=0x80; r[0xD4]=0x80; r[0xD5]=1; } touched=0; ret(); return true; }
      case 5: prob(0x0F); return true;                  // AEAB
      case 6: prob(0x7F); return true;                  // AEC8
      case 7: prob(0xFF); return true;                  // AECE
      case 8: if(prg==7){ prob(0x0F); return true; } return false; // bank 7 $910B
      case 9: if(prg==11){ if(ram[0x50]==1){ p|=FC; ret(); return true; } prob(0x0F); return true; } return false; // bank 11 $85E2; while Mac stands it only picks his breathing
      case 10: a=(u8)(ask(8)); pc+=3; return true;             // $B1E3: choice of 8 (the call of $AEF1 there)
      case 11: { int k=ask(2); a=k?0x80:0x00; p=(p&~(FN|FZ))|(k?FN:FZ); pc+=3; return true; } // $B212: choice of 2 by the sign
      case 13: { if(prg!=7||!freehearts) return false; if(ram[0xBC]==0){ if(ram[0x320]==0x80){ bad=13; return false; } ret(); return true; } /* $320=80: he got tired in this very picture and the hearts are not yet 0 ($88FC): a second loss would start the recovery again; alarm */ if(ask(2)){ ram[0x323]=0; ram[0x324]=1; } return false; } // bank 7 $843E, loss of hearts: they may run out at any loss (superset; the count itself is held at 15). Tired already: nothing
      case 14: if(oldbug==2){ a=0; pc+=3; return true; } a=(u8)ask(8); pc+=3; return true;       // $B344: get-up health, choice of 8 (the call of $AEF1 there)
      case 15: if(oldbug==2){ a=0; pc+=3; return true; } a=(u8)(ask(8)<<5); pc+=3; return true;  // $B37C: length of the count, choice of 8
      case 17: if(prg==7&&!starok){ jam=1; badpc=pc; ret(); return true; } return false; // $83E4: a star starts. Impossible before the 255th hit ($347); alarm in every search
      case 18: if(pc<0xA000&&prg!=7) return false; jam=1; badpc=pc; ret(); return true; // the other places that read $18 or $1E ($A809 between rounds, $BBE4 before a fight, bank 7 $8A4E $8B00 crowd): never reached in a fight; alarm in every search
      case 16: if(ram[0x9F]==0){ jam=1; badpc=pc; ret(); return true; } return false; // $C6AA: a script returns, but no place was kept: alarm, every search reports it as special 1001
      case 12: { u8*r=ram; // $C4FA, Tyson's next picture. A changed guard takes effect only at his next picture; here it may happen in any frame (superset)
          hitcommit= r[0x92]==1; if(!freeguard||!idle(r)) return false; if(r[0x4FF]&0x80){ int k= force>=0? force : ask(2); r[0x92]= k?1:9; } else r[0x92]=9; return false; }
    } return false; }
  bool starok=false; /* tests with stars put in by hand */ int oldbug=0; /* only for the controls of the tests: puts an old mistake back */ bool freehearts=true; bool freeguard; int force; int hitcommit; const u8*OV=0; /* OV: the bytes $D2-$DB themselves, for tests */
  static bool idle(const u8*r){ return r[0x90]==1&&r[0xAC]==1&&r[0x93]>=0x12&&r[0x94]==0x5D&&r[0x95]==0x8D; }
  Rx():freeguard(true),force(-1),hitcommit(0){}
  void from(const Nes&n){ memcpy(ram,n.ram,2048); s=n.s; p=n.p; a=n.a; x=n.x; y=n.y; pc=0xAF06; prg=n.prg; pb=PRG+(prg<<13); tog=0x40; bad=0; jam=0; ins=0; }
  void load(const u8*r){ if(r!=ram) memcpy(ram,r,2048); bad=0; jam=0; ins=0; }
  // s,p,a,x,y of the wait loop are the same at every frame of a fight
  bool frame(const Intent&I,const u8*l,int n){ it=&I; nluck=n; for(int i=0;i<n;i++) lk[i]=l[i]; usedluck=0; u8 s0=s; tog=0x40; pc=0xAF06; p=FU|FI; a=1; x=0; y=0; nmi(0xFFFA);
    for(;;){
#ifdef FASTRX
      if(!hook[pc]&&!plain) fast_rx(*this);
#endif
      if(__builtin_expect(hook[pc],0)){ if(hk()){ ins++; if(ins<=4000) continue; } }
      u8 op= pc>=0xA6D0&&pc<0xA6E5 ? PRG[0x10000+pc] : 0;
#ifdef GENRX
      if(SEEN) SEEN->insert(pc>=0xA000? 0x20000+pc-0xA000 : pc>=0x8000? (prg<<13)+pc-0x8000 : -1);
#endif
#ifdef COVER
      COV[pc>=0xA000? 0x10000+pc : pc>=0x8000? (prg<<13)+pc-0x8000 : 0]=1;
#endif
      step(); ins++; if(op==0x40&&s==s0) break; if(jam||pc<0x8000){ bad=1; badpc=pc; return false; } if(ins>4000){ bad=2; badpc=pc; return false; } }
    if(bad==13) return false; if(bad==9){ usedluck=24; return false; } // more than 24 decisions in one picture: alarm 1009
    ins_last=ins; ins=0;
    if(ram[0x1F]==0){ int k=0; while(!(pc==0xAF06&&ram[0x1F]!=0)){ step(); if(++k>20000||jam){ bad=3; badpc=pc; return false; } } }
    return true; }
  u32 ins_last;
  static void init(){ hook[0xC890]=hook[0xC24A]=hook[0xAF0B]=hook[0xC041]=hook[0xC079]=hook[0xC09D]=hook[0xC0BB]=hook[0xC0E0]=hook[0xB034]=hook[0xC440]=hook[0xA09A]=hook[0xA774]=1; hook[0x8000]=2;
    hook[0x85E9]=3; hook[0xAF8D]=3; hook[0x86D0]=3; hook[0x8A6F]=3; /* camera flashes in the crowd: writes only $40-$46 (its own), $400 $401 $410.. $48A $4A0 (picture) */ hook[0xAFBD]=4; hook[0xAEAB]=5; hook[0xAEC8]=6; hook[0xAECE]=7; hook[0x910B]=8; hook[0x85E2]=9; hook[0xB1E3]=10; hook[0xB212]=11; hook[0xC4FA]=12; hook[0x843E]=13; hook[0xB344]=14; hook[0xB37C]=15; hook[0xC6AA]=16; hook[0x83E4]=17; hook[0xA809]=hook[0xBBE4]=hook[0x8A4E]=hook[0x8B00]=18; }
};
u8 Rx::hook[0x10000];
#ifdef FASTRX
#include "fastrx.hpp"
#endif
