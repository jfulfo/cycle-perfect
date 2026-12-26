// Which frames does the overrun counter (interrupt outside the wait loop) judge differently from the game's own turn counter $85?
// usage: turns ROM in.bin A E
// $85 is sampled at each frame boundary; the running difference (frames - overruns - $85) mod 256 is followed.
#include "nes.hpp"
int main(int c,char**v){ load_rom(v[1]); Nes::brq=0; long A=atol(v[3]),E=atol(v[4]); FILE*f=fopen(v[2],"rb"); static Nes n; n.power(0,0); long k=0; while(k<A){ n.frame_run(fgetc(f)); k++; }
  unsigned l0=n.lag_n; unsigned char s0=n.ram[0x85]; long F0=k; int d=0; long ch=0; unsigned pl=n.lag_n; unsigned char ps=n.ram[0x85]; int hold=0;
  struct R{ long k; unsigned long long cyc; unsigned short pc; unsigned char s,lv,st; int dl,d85; }; R h[5]={};
  while(k<E){ n.frame_run(fgetc(f)); k++; int dl=n.lag_n-pl; int d85=(unsigned char)(n.ram[0x85]-ps); pl=n.lag_n; ps=n.ram[0x85];
    for(int i=4;i>0;i--) h[i]=h[i-1]; h[0]={k,(unsigned long long)n.nmi_cyc,n.nmi_pc,n.nmi_s,n.ram[0x64],n.ram[0x68],dl,d85};
    int nd=(int)(signed char)(unsigned char)((k-F0)-(long)(n.lag_n-l0)-(unsigned char)(n.ram[0x85]-s0));
    if(nd!=d){ if(++hold>=3){ ch++; if(ch<=400){ printf("offset %d -> %d settled at frame %ld:\n",d,nd,k); for(int i=4;i>=0;i--) printf("   frame %ld: interrupt at %04X, cycle %llu, S %02X, level %d, play state %d, overrun %d, turns +%d\n",h[i].k,h[i].pc,h[i].cyc,h[i].s,h[i].lv,h[i].st,h[i].dl,h[i].d85); fflush(stdout);} d=nd; hold=0; } } else hold=0; }
  printf("loop: %ld frames, overruns by position %u, final offset %d, changes of offset %ld, $85 start %02X end %02X\n",k-F0,n.lag_n-l0,d,ch,s0,n.ram[0x85]); }
