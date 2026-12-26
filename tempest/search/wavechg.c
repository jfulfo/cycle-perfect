// BY HAND test: wave number changed during wave 32, then a life is lost. Do the speeds change, are the spikes kept?
#include "core.h"
#include "load.h"
int main(int ac,char**av){ load_all(getenv("ROMDIR")?getenv("ROMDIR"):"local"); int n; u8*m=load_movie(av[1],&n); static S s0,s; power_on(&s0); for(int i=0;i<n;i++){ s0.in_b=m[2*i]; s0.in_k=m[2*i+1]; run(&s0); } s0.in_b=0;
 for(int w=0x1f;w<0x40;w+=(w==0x1f?3:4)){ s=s0; for(int i=0;i<16;i++) s.ram[0x3ac+i]=0x90+i; s.ram[0x46]=w; s.ram[0x9f]=s.ram[0x9f]; int l=s.ram[0x48],st=-1; printf("wave byte %02X speed before %02X%02X:",w,s.ram[0x168],s.ram[0x163]);
  int back=0; for(int i=0;i<6000&&!s.dead;i++){ run(&s); if(s.ram[0]!=st){ st=s.ram[0]; printf(" f%d st%02X",i,st); } if(s.ram[0x48]<l&&s.ram[0]==4&&s.ram[0x201]<0x80&&++back>30) break; }
  printf("\n   lives %d->%d wave %02X speed after %02X%02X nymphs %d open %d spikes",l,s.ram[0x48],s.ram[0x46],s.ram[0x168],s.ram[0x163],s.ram[0x3ab],s.ram[0x111]); for(int i=0;i<16;i++) printf(" %02X",s.ram[0x3ac+i]); printf("\n"); } }
