// Dependency audit: which RAM does each routine called from the main play routine (197A-19C5) read and write
// during real 22-6 play (fires, hammers, random input, random seeds)?
#include <stdint.h>
static int ctx=-1; static unsigned char R_[64][65536],W_[64][65536];
#define RDHOOK(a) (ctx>=0?(void)(R_[ctx][a]=1):(void)0)
#define WRHOOK(a) (ctx>=0?(void)(W_[ctx][a]=1):(void)0)
#include "dk.h"
#include "mk226.h"
#define G(a) RAMB(&m,a)
static M m; static u64 rs=88172645463325252ull; static u32 rn(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs>>11; }
static u16 tgt[64]; static int nt; static int slot(u16 t){ for(int i=0;i<nt;i++) if(tgt[i]==t) return i; tgt[nt]=t; return nt++; }
static void pr(const char*n,u8*b){ printf("  %s",n); for(int a=0x6000;a<0x8000;a++) if(b[a]&&!(a>=0x6B80&&a<0x6C00)){ int e=a; while(e<0x7fff&&b[e+1]) e++; if(e>a) printf(" %04X-%04X",a,e); else printf(" %04X",a); a=e; } puts(""); }
int main(int c,char**v){ rom_load(); long runs=c>1?atol(v[1]):500; for(long n=0;n<runs;n++){ static M base; if(n%50==0) mk_start(&base,22,5,rn()%300,rn()|1,0x80); m=base; G(0x6018)=rn(); G(0x6019)=rn(); G(0x601A)=rn();
    if(n%3){ static const u8 F[5]={0xF0,0xC8,0xA0,0x78,0x50}; G(0x6205)=F[rn()%5]; G(0x6203)=0x20+rn()%0xC0; if(n%3==2){ G(0x6205)=0x78; G(0x6203)=0x70+rn()%24; } } int in=0,h=0; u16 ret=0; u16 sp=0;
    for(int k=0;k<1400&&G(0x600A)==0x0C;k++){ if(h<=0){ static const u8 o[12]={0,1,2,4,8,16,17,18,1,2,4,8}; in=o[rn()%12]; h=(in&16)?1:1+rn()%30; } h--; m.in0=in; if(rn()%64==0) m.in2^=0x80;
      while(m.cyc<FRAME_CYC){ if(m.nmi_pend){ m.nmi_pend=0; m.cyc+=z80_nmi(&m); } u16 pc=m.z.pc.w; if(ctx>=0&&m.z.sp.w>=sp) ctx=-1; if(ctx<0&&pc>=0x197A&&pc<0x19C6&&ROM[pc]==0xCD){ sp=m.z.sp.w; ctx=slot(ROM[pc+1]|ROM[pc+2]<<8); m.cyc+=z80_step(&m); continue; } m.cyc+=z80_step(&m); }
      m.cyc-=FRAME_CYC; if(m.nmi_mask) m.nmi_pend=1; } ctx=-1; }
  for(int i=0;i<nt;i++){ printf("%04X\n",tgt[i]); pr("reads ",R_[i]); pr("writes",W_[i]); } }
