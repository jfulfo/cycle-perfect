// The same machine, faster: `fast_frame(n,b)` leaves n exactly as `n.frame_run(b)` does. For searching and for making snapshots, NOT for checking:
// tools/verify.cpp and the Lean proof must keep the plain core.
// Between two picture events, with no interrupt pending, no sample playing and the banks in their usual places, whole blocks of the
// program run as compiled code (build/fast.inc, made from the ROM by tools/genfast.cpp). Everything else is done by Nes::one().
#pragma once
#include "nes.hpp"
#define FAST_HASH
#include "fast.inc"
#undef FAST_HASH
static bool fast_ready(){ static int r=-1; if(r<0){ unsigned long long h=1469598103934665603ull; for(u8 b:PRG) h=(h^b)*1099511628211ull; r=h==fast_hash; if(!r) fprintf(stderr,"fast.inc is for another ROM: plain core used\n"); } return r; }
#define NZ(v) (N=Z=(v))
#define IO(q) ((u16)((q)-0x2000)<0x6000)
#define GETP() (P0|(N&128)|(Z?0:2)|C|(V?64:0))
#define SETP(q) (P0=(q)&~195,N=(q)&128,Z=!((q)&2),C=(q)&1,V=((q)>>6)&1)
#define LDA(v) (a=(v),NZ(a))
#define LDX(v) (x=(v),NZ(x))
#define LDY(v) (y=(v),NZ(y))
#define ORA(v) (a|=(v),NZ(a))
#define AND(v) (a&=(v),NZ(a))
#define EOR(v) (a^=(v),NZ(a))
#define ADC(v) do{ u8 q_=(v); unsigned r_=a+q_+C; V=((~(a^q_)&(a^r_))>>7)&1; C=r_>>8; a=r_; NZ(a); }while(0)
#define SBC(v) ADC((u8)~(v))
#define CM_(r,v) do{ u8 q_=(v); C=(r)>=q_; u8 d_=(r)-q_; NZ(d_); }while(0)
#define CMP(v) CM_(a,v)
#define CPX(v) CM_(x,v)
#define CPY(v) CM_(y,v)
#define BIT(v) do{ u8 q_=(v); N=q_; V=(q_>>6)&1; Z=q_&a; }while(0)
#define ASL(v) (C=(v)>>7,(v)<<=1,NZ(v))
#define LSR(v) (C=(v)&1,(v)>>=1,NZ(v))
#define ROL(v) do{ u8 c_=C; C=(v)>>7; (v)=(v)<<1|c_; NZ(v); }while(0)
#define ROR(v) do{ u8 c_=C; C=(v)&1; (v)=(v)>>1|c_<<7; NZ(v); }while(0)
#define INC(v) ((v)++,NZ(v))
#define DEC(v) ((v)--,NZ(v))
#define PAD1() (n.strobe?0x40|n.pad>>7:({ u8 r_=n.sh1>>7; n.sh1=n.sh1<<1|1; (u8)(0x40|r_); }))
#define PAD2() (n.strobe?0x40:({ u8 r_=n.sh2>>7; n.sh2=n.sh2<<1|1; (u8)(0x40|r_); }))
static __attribute__((noinline)) void fast_run(Nes&n){
  u8 a=n.a,x=n.x,y=n.y,s=n.s,N,Z,C,V,P0,e=n.early; u16 pc=n.pc; const u64 ev=n.ev; long long left=(long long)(ev-n.cyc); u8*const R=n.ram; SETP(n.p);
  #include "fast.inc"
  disp: { void*t_=TB[pc&0x7FFF]; if(t_) goto *t_; }
  out: n.a=a; n.x=x; n.y=y; n.s=s; n.p=GETP(); n.early=e; n.pc=pc; n.cyc=ev-left;
}
static inline void fast_frame(Nes&n,u8 b){ static const bool ok=fast_ready(); n.pad=b; n.boundary=0;
  while(!n.boundary){ if(ok&&n.nmi_at==NEVER&&!n.dmc_on&&n.pc>=0x8000&&n.bank0==0&&n.bank1==0x4000&&n.ev>n.cyc&&!Nes::inwait(n.pc)){ fast_run(n); if(Nes::inwait(n.pc)){ n.idle0=n.cyc; n.skipidle(); } } n.one(); n.skipidle(); } }
