// the netlist Z80 beside ours on the pins
extern "C" { 
#include "perfectz80.h"
}
static void*Z=0; static int zclk=1; static long T_=0,bad_[8]={0},cmp_=0; static const u8*ROM_;
extern "C" void chip_clk(void*s,int v); extern "C" void*chip_new(void); extern "C" void chip_free(void*);
static const char*PN[8]={"M1","MREQ","RD","WR","IORQ","RFSH","A","D"};
static void put(Board&b){ if(!cpu_readMREQ(Z)&&!cpu_readRD(Z)){ u16 a=cpu_readAddressBus(Z); cpu_writeDataBus(Z,(a&0x4000)?b.u6:ROM_[a&0x3fff]); } else if(!cpu_readIORQ(Z)&&!cpu_readM1(Z)) cpu_writeDataBus(Z,b.vec); }
static void half(Board&b,int v){ chip_clk(Z,v); zclk=v; put(b); }
static long hist[8][2][2]; 
static void cmpr(Board&b){ static const int W[6]={M1N,MREQN,RDN,WRN,IORQN,RFSHN}; bool p[6]={cpu_readM1(Z),cpu_readMREQ(Z),cpu_readRD(Z),cpu_readWR(Z),cpu_readIORQ(Z),cpu_readRFSH(Z)}; cmp_++; for(int i=0;i<6;i++) if(p[i]!=(bool)b.want[W[i]]){ bad_[i]++; hist[i][zclk][p[i]]++; if(bad_[i]<=2) printf("  T %ld clock %s: %s netlist %d mine %d, A %04X/%04X\n",T_,zclk?"high":"low",PN[i],p[i],b.want[W[i]],cpu_readAddressBus(Z),b.A); }
  if(!p[1]||!p[4]){ if(cpu_readAddressBus(Z)!=b.A){ if(bad_[6]++<4) printf("  T %ld: A netlist %04X mine %04X\n",T_,cpu_readAddressBus(Z),b.A); } } if(!p[3]&&!b.want[WRN]&&cpu_readDataBus(Z)!=b.D){ if(bad_[7]++<4) printf("  T %ld: D netlist %02X mine %02X at %04X\n",T_,cpu_readDataBus(Z),b.D,b.A); }
  if(bad_[0]>2000||bad_[6]>2000){ puts("the two have run apart"); exit(6); } }
static void h_pr(Board&b){ if(zclk){ cmpr(b); half(b,0); } cmpr(b); } static void h_ar(Board&b){ T_++; cpu_writeINT(Z,b.n[IRQN]); cpu_writeWAIT(Z,b.n[WAITN]); half(b,1); } static void h_pf(Board&b){ cmpr(b); } static void h_af(Board&b){ cpu_writeWAIT(Z,b.n[WAITN]); half(b,0); }
static void chip_hook(Board&b,const u8*rom){ ROM_=rom; for(int i:{M1N,MREQN,RDN,WRN,IORQN,RFSHN}) b.want[i]=b.n[i]; b.pr=h_pr; b.ar=h_ar; b.pf=h_pf; b.af=h_af; } static void chip_unhook(Board&b){ b.pr=b.ar=b.pf=b.af=0; }
static void chip_reset(int clk){ if(Z) chip_free(Z); Z=chip_new(); cpu_writeRESET(Z,0); zclk=cpu_readCLK(Z); int n=80+(zclk!=clk); for(int i=0;i<n;i++){ zclk=!zclk; chip_clk(Z,zclk); } cpu_writeRESET(Z,1); T_=0; }
static int chip_probe(Board&q){ chip_reset(q.n[PHI]); for(int t=1;t<20;t++){ q.rise(); if(zclk) chip_clk(Z,0); chip_clk(Z,1); zclk=1; if(!cpu_readM1(Z)) return t; q.fall(); chip_clk(Z,0); zclk=0; if(!cpu_readM1(Z)) return -t; } return 99; }
static void chip_report(long fr){ printf("frame %ld: %ld half clocks compared; differences",fr,cmp_); for(int i=0;i<8;i++) if(bad_[i]) printf(" %s %ld (clock high %ld/%ld, low %ld/%ld)",PN[i],bad_[i],hist[i][1][0],hist[i][1][1],hist[i][0][0],hist[i][0][1]); puts(""); fflush(stdout); }
// load the registers of z by a small program from a memory of its own, stop just before the first clock of the instruction at z.pc
template<class C> static void chip_load(C&z){ static u8 mem[0x10000]; int r0=z.R,n=0; for(int pass=0;pass<3;pass++){ memset(mem,0,sizeof mem); int p=0; auto B=[&](int v){ mem[p++]=v; }; auto W=[&](int v){ B(v&255); B(v>>8&255); }; int s=0x100; auto PW=[&](int v){ mem[s++]=v; mem[s++]=v>>8; };
    PW(z.r2[7]<<8|z.f2); PW(z.r2[0]<<8|z.r2[1]); PW(z.r2[2]<<8|z.r2[3]); PW(z.r2[4]<<8|z.r2[5]); PW(z.r[0]<<8|z.r[1]); PW(z.r[2]<<8|z.r[3]); PW(z.r[4]<<8|z.r[5]); PW(z.ix); PW(z.iy); PW(z.r[7]<<8|z.f);
    B(0x31); W(0x100); B(0xF1); B(0x08); B(0xC1); B(0xD1); B(0xE1); B(0xD9); B(0xC1); B(0xD1); B(0xE1); B(0xDD); B(0xE1); B(0xFD); B(0xE1); B(0x3E); B(z.I); B(0xED); B(0x47); B(0x3E); B(r0); B(0xED); B(0x4F); if(z.im==2){ B(0xED); B(0x5E); } else if(z.im==1){ B(0xED); B(0x56); } B(0xF1); B(0x31); W(z.sp); if(z.iff1) B(0xFB); B(0xC3); int jp=p-1; W(z.pc);
    chip_reset(0); cpu_writeINT(Z,1); cpu_writeWAIT(Z,1); int k=0; bool seen=false; for(;;k++){ if(pass==2&&k==n-1) break; if(pass==2&&k==n-7&&z.intS) cpu_writeINT(Z,0); zclk=!zclk; chip_clk(Z,zclk); if(!cpu_readMREQ(Z)&&!cpu_readRD(Z)){ u16 a=cpu_readAddressBus(Z); cpu_writeDataBus(Z,mem[a]); if(a==jp+2) seen=true; } if(seen&&!cpu_readM1(Z)){ n=k+1; break; } if(k>5000){ puts("load failed"); exit(7); } }
    if(pass==0) r0=(r0+(z.R-cpu_readR(Z)))&0x7f|(z.R&0x80); } printf("registers loaded: PC %04X/%04X SP %04X/%04X A %02X/%02X F %02X/%02X HL %02X%02X/%04X I %02X R %02X/%02X, clock %d, INT given %d\n",cpu_readPC(Z),z.pc,cpu_readSP(Z),z.sp,cpu_readA(Z),z.r[7],cpu_readF(Z),z.f,cpu_readH(Z),cpu_readL(Z),z.pr(2),cpu_readI(Z),cpu_readR(Z),z.R,zclk,z.intS); T_=0; }
