// One line per interrupt: number, CPU cycle at the handler's first fetch, interrupted address, stack pointer, hash of all RAM.
// usage: nmitrace ROM inputs outfile [frames] [align] [branch rule]
#include "nes.hpp"
int main(int c,char**v){ if(!load_rom(v[1])) return 1; if(c>6) Nes::brq=atoi(v[6]); static Nes n; n.power(0,c>5?atoi(v[5]):0); FILE*f=fopen(v[2],"rb"),*o=fopen(v[3],"wb"); long N=c>4?atol(v[4]):1L<<60; int b;
  for(long i=0;i<N&&(b=fgetc(f))!=EOF;i++){ n.pad=b; n.boundary=0; while(!n.boundary){ u32 k=n.nmis; n.one(); if(n.nmis!=k){ u32 h=0; for(int j=0;j<2048;j+=4){ u32 w; memcpy(&w,n.ram+j,4); h=h*31+w; } fprintf(o,"%u %lu %04X %02X %08X\n",n.nmis,n.cyc-1,n.nmi_pc,n.s,h); } n.skipidle(); } if(n.viol&V_JAM) break; }
  fclose(o); }
