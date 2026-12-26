// Rx::frame faster (-DFASTRX -I build): between hooks whole blocks of the program run as compiled code (build/fastrx.inc, made from the ROM by tools/genrx.cpp).
// Everything else - hooks, bank changes, $2000-$7FFF, RTI, unknown places, the last instructions before the hang limit - is done by the plain core as before.
// tools/rxtest.cpp compares the two. Bytes of the machine, touched, usedluck, opt, ins_last and COV are the same.
#pragma once
#define NZ(v) (N=Z=(v))
#define IO(q) ((u16)((q)-0x2000)<0x6000)
#define TC(q) (tc|=(u16)((q)-0xD0)<10)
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
#ifdef COVER
#define CV(q) COV[q]=1
#else
#define CV(q) (void)0
#endif
static __attribute__((noinline)) void fast_rx(Rx&m){ if(m.ins>=4000||m.jam) return;
  u8 a=m.a,x=m.x,y=m.y,s=m.s,N,Z,C,V,P0,tc=m.touched; u16 pc=m.pc; int left=4000-(int)m.ins; u8*const R=m.ram; const u8*const pb=m.pb; const int bk=(m.prg<<13); SETP(m.p);
  #include "fastrx.inc"
  disp: { void*t_= pc>=0xA000? TB[0x20000+pc-0xA000] : pc>=0x8000? TB[bk|(pc&0x1FFF)] : 0; if(t_) goto *t_; }
  out: m.a=a; m.x=x; m.y=y; m.s=s; m.p=GETP(); m.pc=pc; m.touched=tc; m.ins=4000-left; }
#undef NZ
#undef IO
#undef TC
#undef AND
#undef BIT
#undef CV
