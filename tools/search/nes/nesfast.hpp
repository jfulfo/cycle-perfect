// nesfast.hpp : fast runner for the small NES emulator. Include it AFTER any copy of nes.hpp; nes.hpp itself is not changed.
//   nf::run(n,lim)       = while(!n.boundary&&n.cyc<lim){ n.trip=0; n.one(); if(n.jam) break; }        (trips ignored)
//   nf::run_trip(n,lim)  = while(!n.boundary&&n.cyc<lim&&!(n.trip&~T_MISALIGN)) n.one();                (loop of frame_run)
//   nf::frame_run(n,a,b) = n.frame_run(a,b)
// Same bytes in the whole Nes struct afterwards. Plain instructions run here on predecoded program bytes; everything special (events of
// the picture chip, interrupts, sample fetches, first visit of an address, odd opcodes) goes through the unchanged Nes::one().
// Call nf::flush() if your program clears Nes::START/OPER or loads another ROM. BUSY, WPC, WBANK and onjump may change at any time.
#pragma once
#include <climits>
namespace nf {
static u32 D[0x80000], ZP[0x2000], RP[0x2000]; // decoded program: label offset | operand<<16 ; 0 = take the slow way
static const u8* rp[32]; static u8* wp[32]; static u32* dm[8];
#ifdef NF_XLAT
#define XL_TABLES
#include NF_XLAT
#undef XL_TABLES
static u32 xplain[XN]; static u8 xhave[XN], xen[XN]; static u32 xmark[0x80000]; static bool xon=false; // xmark: how many blocks contain this address (list below)
static int xhead[0x80000], xnext[sizeof xmem/4], xblk[sizeof xmem/4], xidx[0x80000]; static bool xinit=false;
static void xl_setup(){ if(!xinit){ xinit=true; u64 h=1469598103934665603ull; for(u32 i=0;i<PRGN;i++) h=(h^PRG[i])*1099511628211ull; xon=h==XROM; if(!xon) puts("nesfast: translated blocks are for another ROM, not used"); for(int i=0;i<0x80000;i++) xhead[i]=xidx[i]=-1; for(int b=0;b<XN;b++){ xidx[xoff[b]]=b; for(u32 k=xst[b];k<xst[b+1];k++){ xblk[k]=b; xnext[k]=xhead[xmem[k]]; xhead[xmem[k]]=k; } } }
  memset(xhave,0,sizeof xhave); memset(xen,0,sizeof xen); }
#endif
static Nes* kn=nullptr; static u32 kpm[4]; static int kB=INT_MIN,kW,kM; static void* kJ; static u32 kP;
static u64 slowc=0, fastc=0, entries=0, tset=0, tone=0; static u64 slowop[256];
struct Idle{ u16 tgt; int16_t rel; u8 cy,jmp; u16 w1,w2; }; static Idle idl[4096]; static int nidl=1; static u64 skipped=0;
static void flush(){ memset(D,0,sizeof D); kn=nullptr; nidl=1;
#ifdef NF_XLAT
  xl_setup();
#endif
}
// waiting loop: straight-line body from the target up to this backward jump, only reads, register work and stores to at most two fixed RAM bytes. Then equal registers + equal
// values of these bytes at two visits mean that the loop repeats itself exactly, and whole periods can be skipped.
static int idle_of(u32 o,int back,u8 op){ if(back<=0||back>40||(int)(o&0x1FFF)<back||nidl>4000) return 0; u32 p=o-back; int w[2]={-1,-1},nw=0; auto isio=[](int a_){ return a_>=0x2000&&a_<0x6000&&!(a_<0x4000&&(a_&7)==2); };
  while(p<o){ u8 q=PRG[p]; int L=Nes::len(q), arg=L==2?PRG[p+1]:PRG[p+1]|PRG[p+2]<<8; int st=-1; switch(q){
      case 0x09:case 0x05:case 0x15:case 0x1D:case 0x19:case 0x01:case 0x11: case 0x29:case 0x25:case 0x35:case 0x3D:case 0x39:case 0x21:case 0x31: case 0x49:case 0x45:case 0x55:case 0x5D:case 0x59:case 0x41:case 0x51:
      case 0x69:case 0x65:case 0x75:case 0x7D:case 0x79:case 0x61:case 0x71: case 0xC9:case 0xC5:case 0xD5:case 0xDD:case 0xD9:case 0xC1:case 0xD1: case 0xE9:case 0xE5:case 0xF5:case 0xFD:case 0xF9:case 0xE1:case 0xF1: case 0xA9:case 0xA5:case 0xB5:case 0xBD:case 0xB9:case 0xA1:case 0xB1:
      case 0xA2:case 0xA6:case 0xB6:case 0xBE:case 0xA0:case 0xA4:case 0xB4:case 0xBC:case 0xE0:case 0xE4:case 0xC0:case 0xC4:case 0x24: case 0x0A:case 0x2A:case 0x4A:case 0x6A: case 0xAA:case 0xA8:case 0x8A:case 0x98:case 0xBA:case 0xE8:case 0xC8:case 0xCA:case 0x88: case 0x18:case 0x38:case 0xB8:case 0xEA: break;
      case 0x0D:case 0x2D:case 0x4D:case 0x6D:case 0xCD:case 0xED:case 0xAD:case 0xAE:case 0xAC:case 0xEC:case 0xCC:case 0x2C: if(isio(arg)) return 0; break;
      case 0x85:case 0x86:case 0x84: case 0xE6:case 0xC6: case 0x06:case 0x26:case 0x46:case 0x66: st=arg; break;
      case 0x8D:case 0x8E:case 0x8C: case 0xEE:case 0xCE: if(arg>=0x2000) return 0; st=arg&0x7FF; break;
      default: return 0; }
    if(st>=0&&st!=w[0]&&st!=w[1]){ if(nw==2) return 0; w[nw++]=st; } p+=L; }
  if(p!=o) return 0; Idle&I=idl[nidl]; I.tgt=0; I.rel=-back; I.jmp=op==0x4C; I.w1=w[0]<0?0:w[0]; I.w2=w[1]<0?0:w[1]; return nidl++; }
static void tables(Nes&n){ kn=&n; memcpy(kpm,n.pm,16); bool wr_ok=MAPPER==1; // mapper 5: this board has no memory at 6000, open bus

  for(int i=0;i<32;i++){ u32 b=i<<11; rp[i]=nullptr; wp[i]=nullptr; if(i<4){ rp[i]=n.ram-b; wp[i]=n.ram-b; } else if(i>=12&&i<16){ u8*q=n.wram+(b&0x1FFF)-b; wp[i]=q; if(wr_ok) rp[i]=q; }
    else if(i>=16){ u32 o=n.pm[(b>>13)&3]; rp[i]=(o&0x80000000u)? n.wram+(b&0x1FFF)-b : PRG+(o|(b&0x1FFF))-b; } }
  dm[0]=RP; dm[1]=dm[2]=dm[3]=ZP; for(int i=0;i<4;i++) dm[4+i]=(n.pm[i]&0x80000000u)?ZP:D+n.pm[i]; }
// time of the next event that must happen between the right two instructions
static inline u64 hard(Nes&n){ if(n.evk>=2||n.hit_at!=NEVER) return n.ev; auto T=[&](int l,int d){ return (u64)((long long)n.fs+l*341+d)/3; }; u64 b=T(241,1); int L0=n.evk==0?n.ln:n.ln+1;
  if(!n.hit&&(n.mask&0x18)==0x18){ int H=(n.ctrl&0x20)?16:8,y0=n.oam[0]+1,l=L0>y0?L0:y0; if(l<y0+H&&l<240){ u64 q=T(l,0); if(q<b) b=q; } }
  if(MAPPER==4&&n.m3en&&n.rend()){ int c=(n.m3cnt==0||n.m3rel)?n.m3lat+1:n.m3cnt, l=n.ln+c-1; if(l<240){ u64 q=T(l,256); if(q<b) b=q; } }
  if(MAPPER==5&&n.irq5en&&n.rend()){ if(!n.inframe) return n.ev; int m=(int)n.irq5l+1-(int)n.line5; int l=L0+m-1; if(m>0&&l<240){ u64 q=T(l,-Nes::IR5); if(q<b) b=q; } }
  return b; }
static inline void __attribute__((always_inline)) settle(Nes&n){ if(n.ev>=n.cyc) return;
  if(n.evk<=1&&MAPPER!=5){ // whole lines at once: line starts do nothing here (hard() stops before every line where sprite 0 could count), dot 256 moves the scroll address
    const u64 T=n.cyc*3-n.fs; int l=n.ln; n.evk=1; if(!n.rend()){ if(T>256){ int q=(int)((T-257)/341)+1; l=q>240?240:q; if(l<n.ln) l=n.ln; } }
    else { u32 v=n.v; const u32 h=n.t&0x41F; const bool m4=MAPPER==4; while(l<240&&(u64)(l*341+256)<T){ if((v&0x7000)!=0x7000) v+=0x1000; else { v&=~0x7000u; u32 y_=(v&0x3E0)>>5; if(y_==29){ y_=0; v^=0x800; } else if(y_==31) y_=0; else y_++; v=(v&~0x3E0u)|y_<<5; } v=(v&~0x41Fu)|h; if(m4) n.m3clk(); l++; } n.v=(u16)v; }
    n.ln=l; if(l>=240){ n.evk=2; n.at(241,1); } else if((u64)(l*341)/1<T&&(n.fs+l*341)/3<n.cyc){ n.evk=1; n.at(l,256); } else { n.evk=0; n.at(l,0); } }
  while(n.ev<n.cyc) n.do_ev(); }
// Register accesses that cannot move any event, interrupt or sample fetch: done in place by the emulator's own rd / wr, at the right cycle, with the picture chip brought up to date first.
static inline bool io_w(int a_){ if(a_>=0x2000&&a_<0x4000){ int k=a_&7; return k==3||k==5||k==6||k==7; } if(a_>=0x4011&&a_<=0x4013) return true; if(a_==0x4016||a_==0x4017) return true; return false; }
static inline bool io_r(int a_){ return (a_>=0x2000&&a_<0x4000&&(a_&7)==7)||a_==0x4016||a_==0x4017; }
static inline bool bank_w(int a_){ return a_>=0x8000&&(MAPPER==2||MAPPER==1||(MAPPER==4&&(a_&0xE000)==0x8000)); }
static void __attribute__((noinline)) iow(Nes&n,u64 c0,u32 a_,u32 v){ n.cyc=c0; settle(n); n.cyc=c0+3; n.wr(a_,v); }
static u32 __attribute__((noinline)) ior(Nes&n,u64 c0,u32 a_){ n.cyc=c0; settle(n); n.cyc=c0+3; n.db=a_>>8; return n.rd(a_); }
static void __attribute__((noinline)) bankw(Nes&n,u64 c0,u32 a_,u32 v){ iow(n,c0,a_,v); if(memcmp(kpm,n.pm,16)) tables(n); }
static void __attribute__((noinline)) slow1(Nes&n){ n.one(); }

// Hooks. before(n): called before the instruction at any address in nf::watch[] (set with nf::watch_pc) is executed; return true to stop there, instruction not executed.
// after(n): called after every step that went the slow way (this includes every write to the BUSY byte, every interrupt and every event); return true to stop.
// nf::mark: optional table over program offsets (n.romoff(pc)); before(n) is also called at every address with mark[o]!=0. Set the pointer after filling the table, call nf::flush() after changing it.
// nf::steppc / nf::stepnmi: address before the last slow step / whether that step was the start of an interrupt (NMI); use them in after(n).
static const u8* mark=nullptr; static u16 steppc; static bool stepnmi;
static int watch[4]={-1,-1,-1,-1}; static void watch_pc(int i,int a_){ watch[i]=a_; flush(); }
// optional list Nes::LG (Castlevania III copy): addresses that are not marked there must raise a trip every time, so they stay slow
template<class N> static auto lgkey(int)->decltype((void*)N::LG){ return (void*)N::LG; } template<class N> static void* lgkey(long){ return nullptr; }
// copies with a delayed interrupt mask (Super C: ipoll): an interrupt can still be taken right after SEI
template<class N> static inline auto maskopen(N&n,int)->decltype(n.ipoll,bool()){ return !(n.p&FI)||!(n.ipoll&FI); } template<class N> static inline bool maskopen(N&n,long){ return !(n.p&FI); }
static void* kL; static const u8* kK=nullptr; static u32 RT[256]; static bool ramwatch; // RT: quick decoding of code in RAM, label offset | kind<<16
static inline bool watched(int p_){ return p_==watch[0]||p_==watch[1]||p_==watch[2]||p_==watch[3]; }
struct Ctl{ bool IGN,BND,PRE,AFT; void*h; bool(*before)(void*,Nes&); bool(*after)(void*,Nes&); };
static void __attribute__((noinline,optimize("no-gcse","no-crossjumping"))) core(Nes&n,const u64 lim,const Ctl&K){ const bool IGN=K.IGN;
  static u16 off[1280]; static bool init=false;
  #ifdef NF_XLAT
  // big function: go through a table of labels
  static void* lab[800]; static int nlab=0; if(!nlab) lab[0]=&&L_SLOW; char*const slowp=(char*)&&L_SLOW; auto near_=[&](long q)->u16{ lab[++nlab]=slowp+q; return (u16)nlab; };
  #define NF_TGT(d) lab[(u16)(d)]
  #else
  static auto near_=[](long q)->u16{ if(q>32000||q<-32000){ puts("nesfast: label range"); exit(1); } return (u16)q; };
  #define NF_TGT(d) ((char*)&&L_SLOW+(int16_t)(d))
  #endif
  #define LB(x) near_((char*)&&L_##x-(char*)&&L_SLOW)
  if(__builtin_expect(!init,0)){ init=true; for(int i=0;i<1280;i++) off[i]=0;
    #define S1(x) off[0x##x]=LB(x);
    #define S2(x) off[0x##x]=LB(x); off[0x100|0x##x]=near_((char*)&&R_##x-(char*)&&L_SLOW);
    #define SALL(i,z,zx,a,ax,ay,ix,iy) S1(i) S1(z) S1(zx) S2(a) S1(ax) S1(ay) S1(ix) S1(iy)
    SALL(09,05,15,0D,1D,19,01,11) SALL(29,25,35,2D,3D,39,21,31) SALL(49,45,55,4D,5D,59,41,51) SALL(69,65,75,6D,7D,79,61,71) SALL(C9,C5,D5,CD,DD,D9,C1,D1) SALL(E9,E5,F5,ED,FD,F9,E1,F1) SALL(A9,A5,B5,AD,BD,B9,A1,B1)
    S1(85) S1(95) S2(8D) S1(9D) S1(99) S1(81) S1(91) S1(86) S1(96) S2(8E) S1(84) S1(94) S2(8C)
    S1(A2) S1(A6) S1(B6) S2(AE) S1(BE) S1(A0) S1(A4) S1(B4) S2(AC) S1(BC) S1(E0) S1(E4) S2(EC) S1(C0) S1(C4) S2(CC) S1(24) S2(2C)
    S1(0A) S1(2A) S1(4A) S1(6A) S1(06) S1(26) S1(46) S1(66) S1(E6) S1(C6) S1(16) S1(36) S1(56) S1(76) S1(F6) S1(D6) S2(0E) S2(2E) S2(4E) S2(6E) S2(EE) S2(CE) S1(1E) S1(3E) S1(5E) S1(7E) S1(FE) S1(DE)
    S1(AA) S1(A8) S1(8A) S1(98) S1(BA) S1(E8) S1(C8) S1(CA) S1(88) S1(18) S1(38) S1(58) S1(78) S1(B8) S1(D8) S1(F8) S1(EA) S1(48) S1(08) S1(68) S1(28)
    #define S3(x) off[0x##x]=LB(x); off[0x100|0x##x]=near_((char*)&&X_##x-(char*)&&L_SLOW);
    S3(10) S3(30) S3(50) S3(70) S3(90) S3(B0) S3(D0) S3(F0) S1(4C) S1(6C)
    #define S4(x) off[0x200|0x##x]=near_((char*)&&P_##x-(char*)&&L_SLOW);
    
    #define S5(x) off[0x300|0x##x]=near_((char*)&&Q_##x-(char*)&&L_SLOW); off[0x400|0x##x]=near_((char*)&&W_##x-(char*)&&L_SLOW);
    #define S6(x) off[0x300|0x##x]=near_((char*)&&Q_##x-(char*)&&L_SLOW);
    S5(8D) S5(8E) S5(8C) S6(AD) S6(AE) S6(AC) S6(2C)
    S4(AD) S4(AE) S4(AC) S4(2C) S4(10) S4(30) S4(50) S4(70) S4(90) S4(B0) S4(D0) S4(F0) S4(4C)
     S1(20) S1(60)
    { u32 q_=LB(RAMOP); for(int i=0;i<0x2000;i++) RP[i]=q_; }  }
  if(Nes::BUSY!=kB||Nes::WPC!=kW||MAPPER!=kM||(void*)Nes::onjump!=kJ||PRGN!=kP||lgkey<Nes>(0)!=kL||mark!=kK||!RT[0xA9]){ flush(); kK=mark; kL=lgkey<Nes>(0); kB=Nes::BUSY; kW=Nes::WPC; kM=MAPPER; kJ=(void*)Nes::onjump; kP=PRGN;
    ramwatch=(kW>=0&&kW<0x2000); for(int i=0;i<4;i++) if(watch[i]>=0&&watch[i]<0x2000) ramwatch=true;
    for(int i=0;i<256;i++){ int ln=Nes::len(i),k=0; if(off[i]) k=(i&0x1F)==0x10?0:ln<3?1:off[0x100|i]?2:3; if((i==0x60||i==0x6C)&&kJ) k=0; if(kB>=0&&(kB&0x700)==0x100&&(i==0x20||i==0x48||i==0x08)) k=0; RT[i]=k?off[i]|k<<16:0; } }
  u32 PC_=0;
  // decode: b13 = low 13 bits of the address; 0 = slow
  auto decode=[&](u8 op,u8 lo,u8 hi,int b13,u32 o) __attribute__((noinline)) ->u32{ int ln=Nes::len(op); if(b13+ln>=0x2000) return 0; if(!off[op]) return 0; if(o!=~0u&&mark&&mark[o]) return 0; if(o!=~0u&&kL&&!((const u8*)kL)[o]) return 0; if(kW>=0&&b13==(kW&0x1FFF)) return 0; for(int i=0;i<4;i++) if(watch[i]>=0&&b13==(watch[i]&0x1FFF)) return 0; u32 arg=lo; int id=op; int lowop=op&0x1F;
    if(lowop==0x10){ int t=b13+2+(i8)lo; if(t<0||t>=0x2000) return 0; if(((b13+2)^t)&0xFF00) id|=0x100; else if(o!=~0u&&t<b13){ int k=idle_of(o,b13-t,op); if(k) return off[0x200|op]|(u32)k<<16; } return off[id]|(u32)(u16)(t-b13)<<16; }
    if((op==0x60||op==0x6C)&&kJ) return 0; if((kB&0x700)==0x100&&kB>=0&&(op==0x20||op==0x48||op==0x08)) return 0;
    if(ln==3){ arg=lo|hi<<8; if(o!=~0u&&off[0x300|op]&&(lowop==0x0C||lowop==0x0D||lowop==0x0E)){ bool st_=op<0xA0&&op!=0x2C; if(st_?io_w(arg):io_r(arg)) return off[0x300|op]|arg<<16; if(st_&&bank_w(arg)) return off[0x400|op]|arg<<16; }
      if(off[0x100|op]&&lowop!=0x10){ if(arg<0x2000){ arg&=0x7FF; id|=0x100; } else if(arg<0x4000&&(arg&7)==2&&off[0x200|op]) id|=0x200; else if(arg<0x6000&&!((op==0x8D||op==0x8E||op==0x8C)&&(arg&0xFFF0)==0x4000)) return 0; }
      if(op==0x4C&&o!=~0u&&arg>=0x8000&&(int)(arg&0x1FFF)<=b13&&n.romoff(arg)==(o&~0x1FFFu)+(arg&0x1FFF)&&((PC_^arg)&0xE000)==0){ int k=b13==(int)(arg&0x1FFF)?-1:idle_of(o,b13-(arg&0x1FFF),op); if(k==-1){ idl[nidl]=Idle{0,0,0,1,0,0}; k=nidl++; } if(k>0) idl[k].tgt=arg; if(k>0) return off[0x24C]|(u32)k<<16; } }
    bool st=(op>=0x84&&op<=0x86)||(op>=0x8C&&op<=0x8E)||((op&7)==6&&(op&0xE0)!=0xA0&&(op&0xE0)!=0x80); if(st&&(int)(arg&0x7FF)==kB) return 0; // written address known here: the BUSY byte goes the slow way
    return off[id]|arg<<16; };
  #ifdef NF_XLAT
  static u32 XLC=0; if(!XLC) XLC=near_((char*)&&L_XL-(char*)&&L_SLOW);
  static const void*const xt[]={
  #define XL_LABELS
  #include NF_XLAT
  #undef XL_LABELS
  };
  u32 bx,spc; int slp;
  #endif
  #define GETP(P) (nz=((P&2)?0:1)|((P&0x80)<<8), c=P&1, vf=P&0x40, pr=P&0x3C)
  #define PUTP() (u8)(pr|((nz&0x8080)?0x80:0)|((nz&0xFF)?0:2)|c|vf)
  u32 PC_unused;(void)PC_unused; u8*const ram=n.ram; u32 a,x,y,s,nz,c,vf,pr,d,irqp=0; int rem; u32*ip; u32*last; u32 pcb; u64 L; bool f2002=false; u32*iip=nullptr; int irem=0; u32 icnt=0; u64 isn=0,isn2=0;
 enter: {
    irqp=n.irq||(n.irq5pend&&n.irq5en); if((irqp&&maskopen(n,0))||n.s<n.smin) goto doslow; // s<smin: smin was reset, one() must lower it
    L=hard(n); if(lim<L) L=lim; if(n.nmi_at<L) L=n.nmi_at; if(n.dmc_next<L) L=n.dmc_next; if(n.cyc+8>L) goto doslow; L-=8; { u64 q=L-n.cyc; if(q>1000000000){ q=1000000000; L=n.cyc+q; } rem=(int)q; }
    if(kn!=&n||memcmp(kpm,n.pm,16)) tables(n);
    a=n.a; x=n.x; y=n.y; s=n.s; { u32 P=n.p; GETP(P); } pcb=n.pc&0xE000; ip=dm[n.pc>>13]+(n.pc&0x1FFF); last=nullptr; iip=nullptr; f2002=n.hit_at==NEVER&&n.nmi_at==NEVER&&!n.vbl; }
  #ifdef NF_STAT
  #define CNT fastc++;
  #else
  #define CNT
  #endif
  #define DISP CNT d=*ip; goto *NF_TGT(d);
  #define ARG (d>>16)
  #define NEXT(len,cy) { last=ip; ip+=len; rem-=(cy); if(__builtin_expect(rem<0,0)) goto out; DISP }
  #define O13(q) ((u32)((q)-dm[pcb>>13]))
  #define PC (pcb|O13(ip))
  #define GO(t,cy) { u32 t_=(t); n.lastpc=PC; last=nullptr; pcb=t_&0xE000; ip=dm[t_>>13]+(t_&0x1FFF); rem-=(cy); if(__builtin_expect(rem<0,0)) goto out; DISP }
  #define RD(v,e) { const u8*q_=rp[(e)>>11]; if(__builtin_expect(!q_,0)) goto L_SLOW; v=q_[e]; }
  #define ST(e,v) { u8*q_=wp[(e)>>11]; if(__builtin_expect(!q_,0)){ if(((e)&0xFFF0)!=0x4000) goto L_SLOW; } else { if(__builtin_expect((int)((e)&0x7FF)==kB,0)) goto L_SLOW; q_[e]=(u8)(v); } }
  #define EAX u32 l_=(d>>16&0xFF)+x, e=(ARG+x)&0xFFFF, cr=l_>>8;
  #define EAY u32 l_=(d>>16&0xFF)+y, e=(ARG+y)&0xFFFF, cr=l_>>8;
  #define EIX u32 z_=(ARG+x)&0xFF, e=ram[z_]|ram[(z_+1)&0xFF]<<8;
  #define EIY u32 z_=ARG, l_=ram[z_]+y, e=(l_+(ram[(z_+1)&0xFF]<<8))&0xFFFF, cr=l_>>8;
  #define A_ORA nz=a|=v;
  #define A_AND nz=a&=v;
  #define A_EOR nz=a^=v;
  #define A_LDA nz=a=v;
  #define A_LDX nz=x=v;
  #define A_LDY nz=y=v;
  #define A_ADC { u32 r=a+v+c; vf=(~(a^v)&(a^r)&0x80)>>1; c=r>>8; nz=a=r&0xFF; }
  #define A_SBC { v^=0xFF; A_ADC }
  #define A_CMP { c=a>=v; nz=(a-v)&0xFF; }
  #define A_CPX { c=x>=v; nz=(x-v)&0xFF; }
  #define A_CPY { c=y>=v; nz=(y-v)&0xFF; }
  #define A_BIT { nz=(v&a)|(v&0x80)<<8; vf=v&0x40; }
  #define F_IM(o,A) L_##o: { u32 v=ARG; A NEXT(2,2) }
  #define F_ZP(o,A) L_##o: { u32 v=ram[ARG]; A NEXT(2,3) }
  #define F_ZX(o,A,X) L_##o: { u32 v=ram[(ARG+X)&0xFF]; A NEXT(2,4) }
  #define F_AB(o,A) L_##o: { u32 e=ARG,v; RD(v,e) A NEXT(3,4) } R_##o: { u32 v=ram[ARG]; A NEXT(3,4) }
  #define F_AX(o,A) L_##o: { EAX u32 v; RD(v,e) A NEXT(3,4+cr) }
  #define F_AY(o,A) L_##o: { EAY u32 v; RD(v,e) A NEXT(3,4+cr) }
  #define F_IX(o,A) L_##o: { EIX u32 v; RD(v,e) A NEXT(2,6) }
  #define F_IY(o,A) L_##o: { EIY u32 v; RD(v,e) A NEXT(2,5+cr) }
  #define F_ALL(A,i,z,zx,ab,ax,ay,ix,iy) F_IM(i,A) F_ZP(z,A) F_ZX(zx,A,x) F_AB(ab,A) F_AX(ax,A) F_AY(ay,A) F_IX(ix,A) F_IY(iy,A)
  DISP
  L_SLOW: goto out;
  F_ALL(A_ORA,09,05,15,0D,1D,19,01,11) F_ALL(A_AND,29,25,35,2D,3D,39,21,31) F_ALL(A_EOR,49,45,55,4D,5D,59,41,51) F_ALL(A_ADC,69,65,75,6D,7D,79,61,71) F_ALL(A_CMP,C9,C5,D5,CD,DD,D9,C1,D1) F_ALL(A_SBC,E9,E5,F5,ED,FD,F9,E1,F1) F_ALL(A_LDA,A9,A5,B5,AD,BD,B9,A1,B1)
  F_IM(A2,A_LDX) F_ZP(A6,A_LDX) F_ZX(B6,A_LDX,y) F_AB(AE,A_LDX) F_AY(BE,A_LDX) F_IM(A0,A_LDY) F_ZP(A4,A_LDY) F_ZX(B4,A_LDY,x) F_AB(AC,A_LDY) F_AX(BC,A_LDY)
  F_IM(E0,A_CPX) F_ZP(E4,A_CPX) F_AB(EC,A_CPX) F_IM(C0,A_CPY) F_ZP(C4,A_CPY) F_AB(CC,A_CPY) F_ZP(24,A_BIT) F_AB(2C,A_BIT)
  #define G_ST(z,zx,ab,V,X) L_##z: ram[ARG]=(u8)(V); NEXT(2,3) L_##zx: { u32 e=(ARG+X)&0xFF; ST(e,V) NEXT(2,4) } L_##ab: { u32 e=ARG; ST(e,V) NEXT(3,4) } R_##ab: ram[ARG]=(u8)(V); NEXT(3,4)
  G_ST(85,95,8D,a,x) G_ST(86,96,8E,x,y) G_ST(84,94,8C,y,x)
  // a store that crosses a page first reads the old page: from $3Fxx to $40xx that is a picture chip register, so not here
  #define NOX if(__builtin_expect(cr&&(e>>8)==0x40,0)) goto L_SLOW;
  #define F_IOW(o,V) Q_##o: iow(n,L-rem,ARG,V); NEXT(3,4) W_##o: { u32 p_=PC; bankw(n,L-rem,ARG,V); n.lastpc=p_; last=nullptr; ip=dm[p_>>13]+((p_+3)&0x1FFF); rem-=4; if(__builtin_expect(rem<0,0)) goto out; DISP }
  F_IOW(8D,a) F_IOW(8E,x) F_IOW(8C,y)
  #define F_IOR(o,A) Q_##o: { u32 v=ior(n,L-rem,ARG); A NEXT(3,4) }
  F_IOR(AD,A_LDA) F_IOR(AE,A_LDX) F_IOR(AC,A_LDY) F_IOR(2C,A_BIT)
  L_9D: { EAX NOX ST(e,a) NEXT(3,5) } L_99: { EAY NOX ST(e,a) NEXT(3,5) } L_81: { EIX ST(e,a) NEXT(2,6) } L_91: { EIY NOX ST(e,a) NEXT(2,6) }
  #define M_ASL { c=v>>7; v=(v<<1)&0xFF; nz=v; }
  #define M_LSR { c=v&1; v>>=1; nz=v; }
  #define M_ROL { u32 k=c; c=v>>7; v=((v<<1)|k)&0xFF; nz=v; }
  #define M_ROR { u32 k=c; c=v&1; v=(v>>1)|(k<<7); nz=v; }
  #define M_INC { v=(v+1)&0xFF; nz=v; }
  #define M_DEC { v=(v-1)&0xFF; nz=v; }
  #define G_RM(z,zx,ab,ax,M) L_##z: { u32 v=ram[ARG]; M ram[ARG]=(u8)v; NEXT(2,5) } L_##zx: { u32 e=(ARG+x)&0xFF; if(__builtin_expect((int)e==kB,0)) goto L_SLOW; u32 v=ram[e]; M ram[e]=(u8)v; NEXT(2,6) } \
    L_##ab: goto L_SLOW; R_##ab: { u32 v=ram[ARG]; M ram[ARG]=(u8)v; NEXT(3,6) } L_##ax: { EAX (void)cr; if(__builtin_expect(e>=0x2000||(int)(e&0x7FF)==kB,0)) goto L_SLOW; e&=0x7FF; u32 v=ram[e]; M ram[e]=(u8)v; NEXT(3,7) }
  G_RM(06,16,0E,1E,M_ASL) G_RM(26,36,2E,3E,M_ROL) G_RM(46,56,4E,5E,M_LSR) G_RM(66,76,6E,7E,M_ROR) G_RM(E6,F6,EE,FE,M_INC) G_RM(C6,D6,CE,DE,M_DEC)
  L_0A: { u32 v=a; M_ASL a=v; NEXT(1,2) } L_2A: { u32 v=a; M_ROL a=v; NEXT(1,2) } L_4A: { u32 v=a; M_LSR a=v; NEXT(1,2) } L_6A: { u32 v=a; M_ROR a=v; NEXT(1,2) }
  L_AA: nz=x=a; NEXT(1,2) L_A8: nz=y=a; NEXT(1,2) L_8A: nz=a=x; NEXT(1,2) L_98: nz=a=y; NEXT(1,2) L_BA: nz=x=s; NEXT(1,2)
  L_E8: nz=x=(x+1)&0xFF; NEXT(1,2) L_C8: nz=y=(y+1)&0xFF; NEXT(1,2) L_CA: nz=x=(x-1)&0xFF; NEXT(1,2) L_88: nz=y=(y-1)&0xFF; NEXT(1,2)
  L_18: c=0; NEXT(1,2) L_38: c=1; NEXT(1,2) L_58: if(irqp) goto L_SLOW; pr&=~(u32)FI; NEXT(1,2) L_78: pr|=FI; NEXT(1,2) L_B8: vf=0; NEXT(1,2) L_D8: pr&=~(u32)FD; NEXT(1,2) L_F8: pr|=FD; NEXT(1,2) L_EA: NEXT(1,2)
  #define SMIN if(__builtin_expect(s<n.smin,0)) n.smin=(u8)s;
  L_48: if(__builtin_expect(s<2,0)) goto L_SLOW; ram[0x100|s]=(u8)a; s--; SMIN NEXT(1,3)
  L_08: if(__builtin_expect(s<2,0)) goto L_SLOW; ram[0x100|s]=PUTP()|FB|FU; s--; SMIN NEXT(1,3)
  L_68: if(__builtin_expect(s>=0xFD,0)) goto L_SLOW; s++; nz=a=ram[0x100|s]; SMIN NEXT(1,4)
  L_28: if(__builtin_expect(s>=0xFD||irqp,0)) goto L_SLOW; { s++; u32 P=(ram[0x100|s]&~FB)|FU; GETP(P); } SMIN NEXT(1,4)
  #define BR(o,C) L_##o: if(C){ last=ip; ip+=(i16_)(ARG); rem-=3; if(__builtin_expect(rem<0,0)) goto out; DISP } NEXT(2,2) X_##o: if(C){ last=ip; ip+=(i16_)(ARG); rem-=4; if(__builtin_expect(rem<0,0)) goto out; DISP } NEXT(2,2)
  typedef int16_t i16_;
  // reading $2002 while nothing can change: sprite-0 and blank bits are constant up to the next event
  #define P2002(o,A) P_##o: { if(__builtin_expect(!f2002,0)) goto L_SLOW; u32 v=(n.hit<<6)|(n.ppudb&31); n.w=0; n.ppudb=v; A NEXT(3,4) }
  P2002(AD,A_LDA) P2002(AE,A_LDX) P2002(AC,A_LDY) P2002(2C,A_BIT)
  #define SKIP(I) { u64 k1=(u64)a|(u64)x<<8|(u64)y<<16|(u64)c<<24|(u64)vf<<25|(u64)pr<<32|(u64)s<<40|(u64)ram[I.w1]<<48|(u64)ram[I.w2]<<56; if(iip==ip&&k1==isn&&nz==isn2){ int per=irem-rem; if(per>0&&rem>=per) rem-=rem/per*per; iip=nullptr; } else if(iip!=ip){ iip=ip; icnt=1; isn=k1; isn2=nz; irem=rem; } else if(!(++icnt&(icnt-1))){ isn=k1; isn2=nz; irem=rem; } }
  #define IB(o,C) P_##o: { if(C){ const Idle&I=idl[ARG]; rem-=3; if(rem>=0) SKIP(I) last=ip; ip+=I.rel; if(__builtin_expect(rem<0,0)) goto out; DISP } iip=nullptr; NEXT(2,2) }
  IB(10,!(nz&0x8080)) IB(30,nz&0x8080) IB(50,!vf) IB(70,vf) IB(90,!c) IB(B0,c) IB(D0,nz&0xFF) IB(F0,!(nz&0xFF))
  P_4C: { const Idle&I=idl[ARG]; if(__builtin_expect((u16)(PC+I.rel)!=I.tgt,0)){ u32 t=I.tgt; n.db=t>>8; GO(t,3) } rem-=3; if(rem>=0) SKIP(I) { u32 t=PC+I.rel; n.db=t>>8; n.lastpc=PC; last=nullptr; ip+=I.rel; } if(__builtin_expect(rem<0,0)) goto out; DISP }
  BR(10,!(nz&0x8080)) BR(30,nz&0x8080) BR(50,!vf) BR(70,vf) BR(90,!c) BR(B0,c) BR(D0,nz&0xFF) BR(F0,!(nz&0xFF))
  L_4C: { u32 t=ARG; n.db=t>>8; GO(t,3) }
  L_6C: { u32 q=ARG,q2=(q&0xFF00)|((q+1)&0xFF),l,h; RD(l,q) RD(h,q2) n.db=h; GO(l|h<<8,5) }
  L_20: { if(__builtin_expect(s<3||pcb==0,0)) goto L_SLOW; /* in RAM the push may overwrite the high byte of the target, which is read after it */ u32 r=PC+2; ram[0x100|s]=r>>8; ram[0x100|(s-1)]=(u8)r; s-=2; SMIN u32 t=ARG; n.db=t>>8; GO(t,6) }
  L_60: { if(__builtin_expect(s>=0xFD,0)) goto L_SLOW; u32 t=ram[0x100|(s+1)]|ram[0x100|(s+2)]<<8; if(__builtin_expect((t>=0x1FFF&&t<0x8000)||t==0xFFFF,0)) goto L_SLOW; s+=2; SMIN GO(t+1,6) }
  #ifdef NF_XLAT
  L_XL: bx=ARG; if(last){ n.lastpc=pcb|O13(last); last=nullptr; } if(__builtin_expect(pcb!=xslot[bx]||rem<xpre[bx],0)){ d=xplain[bx]; goto *NF_TGT(d); } goto *xt[bx];
  L_XF: pcb=xslot[bx]; ip=dm[pcb>>13]+(xoff[bx]&0x1FFF); last=nullptr; if(rem<0) goto out; if(!xen[bx]){ DISP } d=xplain[bx]; goto *NF_TGT(d); // block not usable now: the plain way
  L_XS: pcb=spc&0xE000; ip=dm[spc>>13]+(spc&0x1FFF); last=nullptr; if(slp>=0) n.lastpc=slp; goto out;                    // the instruction at spc needs the slow way
  L_XD: pcb=spc&0xE000; ip=dm[spc>>13]+(spc&0x1FFF); last=nullptr; if(__builtin_expect(rem<0,0)) goto out; DISP
  #define XGO(i) { if(__builtin_expect(!xen[i]||rem<xpre[i],0)){ bx=i; goto L_XF; } goto B_##i; }
  #define XSLOW(p,l,c_) { spc=p; slp=l; rem-=c_; goto L_XS; }
  #define XEND(p) { spc=p; goto L_XD; }
  #define XDYN(p) { spc=(p); goto L_XD; }
  #define XIOW(a_,acc_,V) iow(n,L-rem+(acc_),a_,V);
  #define XIOR(a_,acc_) ior(n,L-rem+(acc_),a_)
  #define XBANK(a_,acc_,V) bankw(n,L-rem+(acc_),a_,V);
  #define XRD(v,e) { const u8*q_=rp[(e)>>11]; if(__builtin_expect(!q_,0)) XF; v=q_[e]; }
  #define XST(e,v) { u8*q_=wp[(e)>>11]; if(__builtin_expect(!q_,0)){ if(((e)&0xFFF0)!=0x4000) XF; } else { if(__builtin_expect((int)((e)&0x7FF)==kB,0)) XF; q_[e]=(u8)(v); } }
  #define XL_CODE
  #include NF_XLAT
  #undef XL_CODE
  #endif
  L_RAMOP: { if(!IGN) goto L_SLOW; u32 o_=O13(ip); if(o_>0x1FF0) goto L_SLOW; u32 q=o_&0x7FF; u8 op=ram[q]; u32 rt=RT[op]; { u32 k=rt>>16, g=ram[(q+1)&0x7FF]; if(k>1) g|=ram[(q+2)&0x7FF]<<8; if(k&&!ramwatch&&(k!=2||g>=0x6000)&&(int)(g&0x7FF)!=kB) d=(rt&0xFFFF)|g<<16; else if(k==2&&!ramwatch&&g<0x2000&&(int)(g&0x7FF)!=kB) d=off[0x100|op]|(g&0x7FF)<<16; else d=decode(op,ram[(q+1)&0x7FF],ram[(q+2)&0x7FF],o_,~0u); } if(!d) goto L_SLOW; if(last) n.lastpc=pcb|O13(last); n.trip_pc=o_; n.trip_from=n.lastpc; goto *NF_TGT(d); }
 out: n.pc=PC; if(last) n.lastpc=pcb|O13(last); n.a=a; n.x=x; n.y=y; n.s=s; n.p=PUTP(); n.cyc=L-rem; 
  #ifdef NF_STAT
  { u64 t0=__builtin_ia32_rdtsc(); settle(n); tset+=__builtin_ia32_rdtsc()-t0; entries++; }
  #else
  settle(n);
  #endif
 doslow: { if(K.PRE&&(watched(n.pc)||(mark&&n.pc>=0x8000&&mark[n.romoff(n.pc)&0x7FFFF]))&&K.before(K.h,n)) return; steppc=n.pc; u32 nm0=n.nmis; if(IGN) n.trip=0; u32 pc0=n.pc, o=pc0>=0x8000?n.romoff(pc0):0x80000000u; 
    #ifdef NF_STAT
    { u64 t0=__builtin_ia32_rdtsc(); slow1(n); tone+=__builtin_ia32_rdtsc()-t0; }
    #else
    slow1(n);
    #endif
    #ifdef NF_STAT
    slowc++; slowop[(o>>31)?0:PRG[o]]++;
    #endif
    if(!(o&0x80000000u)&&!D[o]&&Nes::START[o]) { PC_=pc0; D[o]=decode(PRG[o],PRG[o+1],PRG[o+2],o&0x1FFF,o);
    #ifdef NF_XLAT
    // a block runs only when every instruction in it has been seen by one() and may be run fast
    if(D[o]&&xon){ int h=xidx[o]; if(h>=0) xplain[h]=D[o]; for(int k=xhead[o];k>=0;k=xnext[k]){ int b=xblk[k]; if(++xhave[b]==xcnt[b]) xen[b]=1; } if(h>=0&&xen[h]) D[o]=XLC|(u32)h<<16; for(int k=xhead[o];k>=0;k=xnext[k]){ int b=xblk[k]; if(xen[b]&&D[xoff[b]]) D[xoff[b]]=XLC|(u32)b<<16; } }
    #endif
    }
stepnmi=n.nmis!=nm0; if(K.AFT&&K.after(K.h,n)) return; if((K.BND&&n.boundary)||n.cyc>=lim||(IGN&&n.jam)) return; if(!IGN&&(n.trip&~T_MISALIGN)) return; goto enter; }
}
static inline void run(Nes&n,u64 lim){ if(!n.boundary&&n.cyc<lim) { static const Ctl K{true,true,false,false,nullptr,nullptr,nullptr}; core(n,lim,K); } }
// H::BND: stop at the frame boundary; H::PRE: use before(). H::IGN: trips are cleared before every instruction and a halted CPU stops the run
template<class H> static inline void run_hook(Nes&n,u64 lim,H&h){ if((H::BND&&n.boundary)||n.cyc>=lim) return; Ctl K{H::IGN,H::BND,H::PRE,true,&h,[](void*q,Nes&m){ return ((H*)q)->before(m); },[](void*q,Nes&m){ return ((H*)q)->after(m); }}; core(n,lim,K); }
static inline void run_trip(Nes&n,u64 lim){ if(!n.boundary&&n.cyc<lim&&!(n.trip&~T_MISALIGN)) { static const Ctl K{false,true,false,false,nullptr,nullptr,nullptr}; core(n,lim,K); } }
static void frame_run(Nes&n,u8 a,u8 b_=0){ n.pad=a; n.pad2=b_; n.boundary=0; n.polled=0; run_trip(n,n.cyc+200000); if(!n.polled) n.lag++; }
}
