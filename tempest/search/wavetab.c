// BY HAND test: wave number changed during wave 32, then a life is lost. Do the speeds change, are the spikes kept?
#include "core.h"
#include "load.h"
int main(int ac,char**av){ load_all(getenv("ROMDIR")?getenv("ROMDIR"):"local"); int n; u8*m=load_movie(av[1],&n); static S s0,s; power_on(&s0); for(int i=0;i<n;i++){ s0.in_b=m[2*i]; s0.in_k=m[2*i+1]; run(&s0); } s0.in_b=0;
 for(int w=0;w<0x63;w++){ s=s0; s.ram[0x46]=w; int l=s.ram[0x48],back=0; for(int i=0;i<3000&&!s.dead;i++){ run(&s); if(s.ram[0x48]<l&&s.ram[0]==4&&s.ram[0x201]<0x80&&++back>5) break; }
  // spiker min and max sit in tables of the game; print the 5 speeds, open, and the raw parameter bytes
  printf("%d %d %d %d",w+1,0x10000-(s.ram[0x168]<<8|s.ram[0x163]),s.ram[0x111]!=0,s.ram[0x3ab]); for(int a=0x129;a<0x16a;a++) printf(" %02X",s.ram[a]); printf("\n"); } }
