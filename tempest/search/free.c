// BY HAND test movie (spikes at frame FP): which RAM still changes while our own program loops? Analysis only.
#include "core.h"
#include "load.h"
int main(int ac,char**av){ load_all(getenv("ROMDIR")?getenv("ROMDIR"):"local"); int n,fp=atoi(av[2]); u8*m=load_movie(av[1],&n); static S s; power_on(&s); u8 sp[16]={0xa8,0xa8,0x20,0x20,0x20,0xa8,0xa8,0xa5,0x51,0x75,0x4b,0xa6,0x40,0x95,0x6e,0x60};
 for(int i=0;i<n;i++){ s.in_b=m[2*i]; s.in_k=m[2*i+1]; run(&s); if(i+1==fp) memcpy(s.ram+0x3ac,sp,16); } printf("pc %04X\n",s.pc); static u8 a[0x800],c[0x800],v[0x1000]; memcpy(a,s.ram,0x800); memcpy(v,s.vram,0x1000); u64 r=99;
 for(int i=0;i<3000&&!s.dead;i++){ r=r*6364136223846793005ull+1; s.in_b=(r>>40)&28; s.in_k=(r>>50)&15; run(&s); for(int j=0;j<0x800;j++) if(s.ram[j]!=a[j]) c[j]=1; } int vc=0; for(int j=0;j<0x1000;j++) if(s.vram[j]!=v[j]) vc++;
 printf("after 3000 frames dead %d pc %04X, vector RAM bytes changed %d\nRAM changed:",s.dead,s.pc,vc); for(int j=0;j<0x800;j++) if(c[j]) printf(" %X",j); printf("\n"); }
