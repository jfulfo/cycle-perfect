// The timing part of the Pac-Man board, gate by gate: clock dividers, counters of the picture, vertical blank, interrupt, reset, and the unit that shares the memory between
// processor and picture and makes the processor wait. Our own program. It says what Midway's drawing says: "PACMAN B VERSION LOGIC BOARD CIRCUITRY" (parts and operating manual,
// December 1980, p. 32) and M051-00932-B030, the replacement of Namco's chip 285 (p. 36). Comments such as "8B 4-5" are places and pins on the board.
// Driven by events; every output of a gate has one delay (ps). Not in it: picture and sound output, power supply, and anything that the drawing does not show.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64; typedef int64_t i64;
enum Net { CK18, A8Q, B8Q, MHZ6, M6S, H1, H2,H4,H8,H16,H32,H64,H128,H256N, TC3R, TC3S, LDH, H256,
  HBL, HS, HSN, V1,V2,V4,V8,V16,V32,V64,V128,VSN, TC2R, TC2S, LDV, NV, VBL, WDTC, RESN, IRQN, PHI,
  MREQN, RFSHN, A14, A12, RDN, WRN, M1N, IORQN, CSN, N6, U1CK, Y0RD, Y2WR, WREQN, U2A, U2B, C6B, U4A, U4B, RPN, WPN, S13, S4, CKN, WAITN,
  A1H2H, V7L4, VRAMN, POR, FREEZE, IRQON, NNET };
struct Ev{ i64 t; u32 seq; int net; u8 v; };
struct Board {
  u8 n[NNET]; u8 pv[NNET]; bool has[NNET]; int dl[NNET]; i64 last[NNET];
  i64 now=0; u64 k=0; u32 seq=0; std::vector<Ev> q;
  u8 st3R=0,st3S=4,st2R=12,st2S=7,wd=0;
  u8 ram[0x1000]; u8 in0=255,in1=255,dsw=0xC9; u8 u6=0,vec=0; u16 A=0; u8 D=0; int unm=0xBF; u64 ur=88172645463325252ULL;
  long nVbl=0; long phi=0; i64 tVbl=0,tPhiR=0,tPhiF=0; long wrN=0,unmapped=0,shortStrobe=0; i64 ckLow=0, minStrobe=1e12; bool strobeRd=false;
  static u64 rng(u64&s){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
  void delays(int mode,u64 seed){ // ns, typical and maximum from the TI LS and Zilog Z80A data sheets; mode 0 typical, 1 maximum, 2 random between 0.3 typical and maximum, 3 0.3 typical
    seed=seed*0x9E3779B97F4A7C15ULL+1; for(int i=0;i<8;i++) rng(seed);
    auto S=[&](int net,double typ,double mx){ double d= mode==0?typ: mode==1?mx: mode==3?0.3*typ: 0.3*typ+(mx-0.3*typ)*((rng(seed)>>11)*(1.0/9007199254740992.0)); dl[net]=(int)(d*1000); };
    for(int i=0;i<NNET;i++) dl[i]=0;
    for(int i:{A8Q,B8Q}) S(i,15,20); for(int i:{MHZ6,M6S,PHI}) S(i,10,18); for(int i:{H1,V1,HBL,HS,HSN,VBL,IRQN,U2A,U2B,U4A,U4B}) S(i,20,40);
    for(int i:{H2,H4,H8,H16,H32,H64,H128,H256N,V2,V4,V8,V16,V32,V64,V128,VSN}) S(i,16,27); for(int i:{TC3R,TC3S,TC2R,TC2S,WDTC}) S(i,18,35);
    for(int i:{LDH,LDV,H256,NV,RESN,N6,U1CK,C6B,RPN,WPN,S13,S4,CKN,V7L4,VRAMN}) S(i,10,15); for(int i:{CSN,Y0RD,Y2WR,WREQN}) S(i,22,38); for(int i:{WAITN,A1H2H}) S(i,9,20); S(IRQON,20,35);
    S(MREQN,50,85);S(RDN,55,95);S(WRN,45,80);S(M1N,60,100);S(RFSHN,70,130);S(IORQN,45,85);S(A14,60,110);S(A12,60,110); }
  void sched(int net,u8 v){ // inertial: a newer value replaces a pending one
    if(has[net]){ if(pv[net]==v) return; for(size_t i=0;i<q.size();i++) if(q[i].net==net){ q[i]=q.back(); q.pop_back(); break; } has[net]=false; if(n[net]==v) return; }
    else if(n[net]==v) return;
    has[net]=true; pv[net]=v; q.push_back({now+dl[net],seq++,net,v}); }
  u8 busread(){ if(!(A&0x1000)){ u16 a=A&0xfff; if((a&0xC00)==0x800){ unmapped++; return unm<0?(u8)rng(ur):unm; } return ram[a]; }
    switch(A&0xC0){ case 0: return in0; case 0x40: return in1; case 0x80: return dsw; default: return 0; } }
  void write(){ wrN++; if(!(sA&0x1000)){ u16 a=sA&0xfff; if((a&0xC00)!=0x800) ram[a]=sD; return; }
    if((sA&0xC0)==0){ if((sA&7)==0) sched(IRQON,sD&1&n[RESN]); } else if((sA&0xC0)==0xC0){ wd=0; comb(WDTC); } }
  void init(){ memset(n,0,sizeof n); memset(pv,0,sizeof pv); memset(has,0,sizeof has); memset(last,0,sizeof last); memset(ram,0,sizeof ram); q.clear();
    for(int g:{MREQN,RFSHN,RDN,WRN,M1N,IORQN,FREEZE,IRQN,LDH,LDV}) n[g]=1; }
  void settle(){ int sv[NNET]; memcpy(sv,dl,sizeof dl); memset(dl,0,sizeof dl); outH();outV(); for(int i=0;i<40;i++){ for(int g=0;g<NNET;g++) comb(g); while(!q.empty()){ Ev e=q.back(); q.pop_back(); has[e.net]=false; n[e.net]=e.v; } } memcpy(dl,sv,sizeof dl); }
  void outH(){ sched(H2,st3R&1);sched(H4,st3R>>1&1);sched(H8,st3R>>2&1);sched(H16,st3R>>3&1);sched(H32,st3S&1);sched(H64,st3S>>1&1);sched(H128,st3S>>2&1);sched(H256N,st3S>>3&1); }
  void outV(){ sched(V2,st2R&1);sched(V4,st2R>>1&1);sched(V8,st2R>>2&1);sched(V16,st2R>>3&1);sched(V32,st2S&1);sched(V64,st2S>>1&1);sched(V128,st2S>>2&1);sched(VSN,st2S>>3&1); }
  void comb(int g){ switch(g){
    case MHZ6: sched(g,!n[B8Q]); break; case M6S: sched(g,n[A8Q]); break;                    // 8B 14-13; 8B 2-3 from /Q
    case TC3R: sched(g,n[H1]&&n[H2]&&n[H4]&&n[H8]&&n[H16]); break; case TC3S: sched(g,n[TC3R]&&n[H32]&&n[H64]&&n[H128]&&n[H256N]); break; case LDH: sched(g,!n[TC3S]); break;
    case H256: sched(g,!n[H256N]); break;                                                   // 2P 2,3-1
    case TC2R: sched(g,n[V1]&&n[V2]&&n[V4]&&n[V8]&&n[V16]); break; case TC2S: sched(g,n[TC2R]&&n[V32]&&n[V64]&&n[V128]&&n[VSN]); break; case LDV: sched(g,!n[TC2S]); break;
    case NV: sched(g,!(n[V32]&&n[V64]&&n[V128])); break;                                    // 3P 9,10,11-8
    case WDTC: sched(g,wd==15); break; case RESN: sched(g,!n[WDTC]); break;                 // 9C 15; 7L 12-13
    case PHI: sched(g,!n[H1]); break;                                                       // 8B 4-5
    case CSN: sched(g,!(!n[MREQN]&&n[RFSHN]&&n[A14])); break;                               // 7M Y3
    case N6: sched(g,!n[M6S]); break; case C6B: sched(g,!n[N6]); break;                     // 285: U3 5-4, U3 2,3-1
    case U1CK: sched(g,!(n[N6]||n[H1])); break;                                             // U1 9,8-10
    case Y0RD: sched(g,!(!n[CSN]&&!n[RDN]&&!n[H2])); break; case Y2WR: sched(g,!(!n[CSN]&&n[RDN]&&!n[H2])); break; case WREQN: sched(g,!(!n[CSN]&&!n[RDN]&&n[H2])); break; // U0 12, 10, 11
    case RPN: sched(g,!(n[H1]||!n[U4A])); break; case WPN: sched(g,!(!n[U4A]||!n[U4B])); break;                                                                  // U3 13, 10
    case S13: sched(g,!(n[U2A]||n[RPN])); break; case S4: sched(g,!(n[U2B]||n[WPN])); break; case CKN: sched(g,!(n[S13]||n[S4])); break;                         // U1 13, 4, 1
    case WAITN: sched(g,n[WREQN]&&n[FREEZE]); break;                                        // 7H 4,5-6
    case A1H2H: sched(g,n[H1]&&n[H2]); break; case V7L4: sched(g,!(n[A12]||n[CKN])); break; case VRAMN: sched(g,!(n[V7L4]||n[A1H2H])); break; // 7H, 7L, 7L
    default: break; } }
  void change(int net,u8 v){ n[net]=v; last[net]=now;
    switch(net){
    case CK18: if(!v){ u8 a=n[A8Q],b=n[B8Q]; sched(A8Q,!b?!a:0); sched(B8Q,a?!b:0); } break;   // 8A LS107, falling edge
    case A8Q: comb(M6S); break; case B8Q: comb(MHZ6); break;
    case MHZ6: if(v){ bool en=n[H1],tr=n[TC3R],ld=!n[LDH]; sched(H1,!n[H1]); if(en) st3R=(st3R+1)&15; if(ld) st3S=4; else if(tr) st3S=(st3S+1)&15; outH(); } break; // 8C, 3R, 3S
    case M6S: comb(N6); break; case N6: comb(U1CK); comb(C6B); if(v) sched(U4B,n[H1]); break; case C6B: if(v) sched(U4A,n[H1]); break;
    case U1CK: if(v){ sched(U2A,n[Y0RD]); sched(U2B,n[Y2WR]); } break;
    case H1: comb(TC3R);comb(PHI);comb(U1CK);comb(RPN);comb(A1H2H); break;
    case H2: comb(TC3R);comb(Y0RD);comb(Y2WR);comb(WREQN);comb(A1H2H); if(v&&strobeRd) { u6=pend6; strobeRd=false; } break;                                      // U6: latch at the rise of 2H
    case H4: case H8: comb(TC3R); break;
    case H16: comb(TC3R); if(v){ bool d=n[H64]; if(n[HBL]){ sched(HS,d); sched(HSN,!d); } if(n[H256]) sched(HBL,!(n[H64]&&n[H32])); } break;                       // 3N, 3N
    case H32: case H64: case H128: comb(TC3S); break; case H256N: comb(TC3S); comb(H256); break;
    case H256: if(!v) sched(HBL,0); break; case HBL: if(!v){ sched(HS,1); sched(HSN,0); } break;
    case TC3R: comb(TC3S); break; case TC3S: comb(LDH); break;
    case HSN: if(v){ bool en=n[V1],tr=n[TC2R],ld=!n[LDV]; sched(V1,!n[V1]); if(ld){ st2R=12; st2S=7; } else { if(en) st2R=(st2R+1)&15; if(tr) st2S=(st2S+1)&15; } outV(); } break; // 5M, 2R, 2S
    case V1: case V2: case V4: case V8: comb(TC2R); break; case V16: comb(TC2R); if(v) sched(VBL,!n[NV]?1:0); break;                                              // 5M
    case V32: case V64: case V128: comb(TC2S); comb(NV); break; case VSN: case TC2R: comb(TC2S); break; case TC2S: comb(LDV); break;
    case VBL: if(v){ nVbl++; tVbl=now; if(n[IRQON]) sched(IRQN,0); if(!n[POR]) wd=15; else wd=(wd+1)&15; comb(WDTC); } break;                                       // 8C, 9C (POR = LOAD input: low while power-on or SW1)
    case WDTC: comb(RESN); break; case RESN: if(!v) sched(IRQON,0); break; case IRQON: if(!v) sched(IRQN,1); break;
    case MREQN: case RFSHN: case A14: comb(CSN); break; case A12: comb(V7L4); break; case CSN: case RDN: comb(Y0RD);comb(Y2WR);comb(WREQN); break;
    case U2A: comb(S13); break; case U2B: comb(S4); break; case U4A: comb(RPN); comb(WPN); break; case U4B: comb(WPN); break; case RPN: comb(S13); break; case WPN: comb(S4); break;
    case S13: case S4: comb(CKN); break; case WREQN: comb(WAITN); break;
    case CKN: comb(V7L4); if(!v){ ckLow=now; sA=A; sD=D; if(n[U2B]){ strobeRd=true; pend6=busread(); } } else { minStrobe=std::min(minStrobe,now-ckLow); if(!n[U2B]) write(); } break;
    case A1H2H: case V7L4: comb(VRAMN); break;
    case PHI: if(v){ phi++; tPhiR=now; } else tPhiF=now; break;
    default: break; } }
  u8 pend6=0; u16 sA=0; u8 sD=0; // address and data at the start of the strobe: the CPU changes them only after its end, by less than an output delay
  void step(){ i64 tc=(i64)((k+1)*27126736ULL/1000); size_t b=q.size(); i64 tb=tc; u32 sb=0; for(size_t i=0;i<q.size();i++) if(q[i].t<tb||(q[i].t==tb&&(b==q.size()||q[i].seq<sb))){ tb=q[i].t; sb=q[i].seq; b=i; }
    if(b==q.size()){ k++; now=tc; change(CK18,k&1); } else { Ev e=q[b]; q[b]=q.back(); q.pop_back(); has[e.net]=false; now=e.t; if(n[e.net]!=e.v) change(e.net,e.v); } }
  void rise(){ long p=phi; while(phi==p) step(); }
  void fall(){ i64 f=tPhiF; while(tPhiF==f) step(); }
};
