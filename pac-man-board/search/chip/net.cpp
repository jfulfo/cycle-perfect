// net: as lock, with the netlist Z80 (perfectz80) on the same clock, WAIT, INT, RESET and data as mine; its pins are compared every half clock.
// lock MOVIE FRAMES MODE SEED [L [FROM]] (L = clock after the VBLANK edge at which the first fetch begins; FROM = frame at which the gate model takes over the state of the fast one): gate model and fast emulator side by side, every instruction: start time, registers; every frame: RAM
#include "cpu.h"
#include "chip.h"
extern "C" { void f_init(int); void f_in(int,int); int f_wrap(); int f_step(); long f_time(); unsigned char*f_mem(); unsigned char*f_rom(); long f_badrd(); void f_regs(unsigned short*); void f_setcyc(int); int f_cyc(); int f_mask(); int f_vec(); int f_pend(); void f_run(); void f_z(unsigned char*); void f_regs2(unsigned short*); }
int main(int c,char**v){ FILE*f=fopen(v[1],"rb"); if(!f) return 2; std::vector<u8> mv(20000000); size_t n=fread(mv.data(),1,mv.size(),f)/2; fclose(f);
  long N=atol(v[2]); int mode=atoi(v[3]),seed=atoi(v[4]); int L=c>5?atoi(v[5]):3; f_init(0xC9); const char*d=getenv("DIP"); int dsw=d?strtol(d,0,16):0xC9;
  static Board b; b.init(); b.dsw=dsw; b.delays(mode,seed); b.n[POR]=0; b.wd=seed&15; b.settle(); if(!b.n[RESN]) {} static Cpu z(b,f_rom());
  for(int i=0;i<2;i++){ long k=b.nVbl; while(b.nVbl==k) b.step(); } b.n[POR]=1; while(!b.n[RESN]) b.step(); i64 rs=b.now,edge=b.tVbl; int i=0; // reset released
  { static Board q; q=b; int ck=b.n[PHI]; int x=chip_probe(q); printf("netlist: clock %s at the release of RESET, first M1 in clock %d after it (mine: %d)\n",ck?"high":"low",x,L); } chip_reset(b.n[PHI]); chip_hook(b,f_rom());
  for(i=1;i<L;i++){ b.rise(); if(i==1) z.mRes=b.now-rs; } z.t=L-1; memcpy(b.ram,f_mem(),0x1000); b.phi=0; f_setcyc(L-3); long F0=c>6?atol(v[6]):0;
  long fr=0,ins=0; long prev=0; auto inp=[&](long k){ int a=k<(long)n?mv[2*k]:0,e=k<(long)n?mv[2*k+1]:0; f_in(a,e); b.in0=~a; b.in1=~e; }; inp(0); long off=0;
  if(F0){ chip_unhook(b); for(fr=0;fr<F0;fr++){ inp(fr); f_run(); } inp(fr); N+=F0; unsigned short o[8]; unsigned char y[7]; f_regs(o); z.pc=o[0];z.sp=o[1];z.r[7]=o[2]>>8;z.f=o[2];z.setpr(0,o[3]);z.setpr(1,o[4]);z.setpr(2,o[5]);z.ix=o[6];z.iy=o[7]; f_regs2(o); z.r2[7]=o[0]>>8;z.f2=o[0]; for(int k=0;k<3;k++){ z.r2[2*k]=o[k+1]>>8; z.r2[2*k+1]=o[k+1]; }
    f_z(y); z.I=y[0];z.R=y[1];z.iff1=y[2];z.iff2=y[3];z.im=y[4];z.halt=y[5];z.eiL=y[6]; b.vec=f_vec(); memcpy(b.ram,f_mem(),0x1000); b.n[IRQON]=f_mask(); if(!f_pend()){ puts("no interrupt pending at the start"); return 1; }
    long k=b.nVbl; b.n[IRQN]=1; while(b.nVbl==k) b.step(); for(int i=0;i<f_cyc()+2;i++) b.rise(); z.intS=!b.n[IRQN]; b.wrN=z.nwr=0; off=f_time()+2-z.t; chip_load(z); chip_hook(b,f_rom()); }
  while(fr<N){ if(f_wrap()){ fr++; inp(fr); if(fr%10==0) chip_report(fr); // RAM without the stack bytes (undocumented flag bits)
      for(int a=0;a<0x1000;a++) if((a<0x800||a>=0xC00)&&b.ram[a]!=f_mem()[a]&&!(a>=0xF80&&a<0xFF0)&&!(z.nwr==b.wrN+1&&a==(z.ca&0xfff))){ printf("RAM differs in frame %ld at %04X: gate %02X fast %02X\n",fr,a+0x4000,b.ram[a],f_mem()[a]); return 1; } }
    if(z.nwr-b.wrN>1||z.nwr<b.wrN){ printf("write strobes %ld, CPU writes %ld in frame %ld\n",b.wrN,z.nwr,fr); return 1; } long tf=f_time(); int fi=f_step(); bool gi=z.step(); ins++; u16 o[8]; f_regs(o); long tn=f_time();
    u16 g[8]={z.pc,z.sp,(u16)(z.r[7]<<8|z.f),z.pr(0),z.pr(1),z.pr(2),z.ix,z.iy}; bool ok= fi==gi && z.t+off-2==tn; for(int k=0;k<8;k++) if(k==2? (o[k]^g[k])&0xffd7 : o[k]!=g[k]) ok=false;
    if(!ok){ printf("DIFFERENT after %ld instructions, frame %ld, instruction began at %ld: end fast %ld gate %ld, irq %d %d\n",ins,fr,tf,tn,z.t+off-2,fi,gi); for(int k=0;k<8;k++) printf(" %04X/%04X",o[k],g[k]); puts(""); return 1; } prev=tn; }
  printf("EQUAL: %ld frames, %ld instructions, %ld interrupts, RAM reads %ld waits %ld, writes %ld strobes %ld, unmapped reads %ld; margins ns: WAIT %.0f INT %.0f RESET %.0f DATA %.0f, shortest strobe %.0f\n",fr,ins,z.irqs,z.reads,z.waits,z.nwr,b.wrN,b.unmapped,z.mWait/1e3,z.mInt/1e3,z.mRes/1e3,z.mData/1e3,b.minStrobe/1e3); chip_report(fr); return 0; }
