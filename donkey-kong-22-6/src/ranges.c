// Lowest and highest value of every work-RAM and video-RAM byte during 22-6 play, sampled at interrupt time and at random
// instructions. Only a starting point for the table of the Lean proof (lean/), which checks every claim itself.
// Output: "addr lo hi first" per line (first = value on the first play frame if the same in all runs, else -1).
#include <stdint.h>
#include "dk.h"
#include "mk226.h"
#define G(a) RAMB(&m,a)
static M m; static u64 rs=88172645463325252ull; static u32 rn(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs>>11; }
static int lo[0x1800],hi[0x1800],fst[0x1800],have;
static void smp(void){ for(int i=0;i<0x1800;i++){ int v; if(i<0xC00) v=m.ram[i]; else if(i>=0x1400) v=m.vid[i-0x1400]; else continue; if(v<lo[i]) lo[i]=v; if(v>hi[i]) hi[i]=v; } }
int main(int c,char**v){ rom_load(); for(int i=0;i<0x1800;i++) lo[i]=255,hi[i]=0,fst[i]=-2; long runs=atol(v[1]); static M base; for(long n=0;n<runs;n++){ if(n%20==0) mk_start(&base,22,5,rn()%300,rn()|1,0x80); m=base;
    if(n%20==0) for(int i=0;i<0x1800;i++){ int q= i<0xC00?m.ram[i]: i>=0x1400?m.vid[i-0x1400]:0; fst[i]= fst[i]==-2||fst[i]==q? q:-1; }
    G(0x6018)=rn(); G(0x6019)=rn(); G(0x601A)=rn();
    if(n%3){ static const u8 F[5]={0xF0,0xC8,0xA0,0x78,0x50}; G(0x6205)=F[rn()%5]; G(0x6203)=0x20+rn()%0xC0; if(n%3==2){ G(0x6205)=0x78; G(0x6203)=0x70+rn()%24; } } int in=0,h=0;
    for(int k=0;k<1400&&G(0x600A)==0x0C;k++){ smp(); if(h<=0){ static const u8 o[12]={0,1,2,4,8,16,17,18,1,2,4,8}; in=o[rn()%12]; h=(in&16)?1:1+rn()%30; } h--; m.in0=in; if(rn()%64==0) m.in2^=0x80; dk_frame(&m); } }
  for(int i=0;i<0x1800;i++) if(i<0xC00||i>=0x1400) printf("%d %d %d %d\n",0x6000+i,lo[i],hi[i],fst[i]); }
