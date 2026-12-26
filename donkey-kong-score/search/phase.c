// phase FILE FROM: for the endless statement. Checks along a movie that the fires' two own counters (+13h modulo 18, +16h modulo 43) depend only on the number of
// frames in which fires are processed, counts those frames per lap of the difficulty counter, and lists which memory cells ever change.
#ifndef FIXED // -DFIXED: the fixed-wait model (DMA wait always 8n+4 cycles, no sound processor)
#define WITH_SND
#endif
#include "dk.h"
#include "movie.h"
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); int A=atoi(v[2]); static M m; dk_reset(&m,0x80); u8 b[2]; int n=0; static u8 lo[0xC00],hi[0xC00]; memset(lo,255,sizeof lo); int p13[5],p16[5]; long N=0,odd13=0,odd16=0,upd=0; long mark=-1,Nm=0; int nm=0; long cyc[2000]={0}; int pc[70000]={0};
  while(fread(b,1,2,f)==2){ int d0=G(&m,0x6381); mv_fr(&m,0,b[0],b[1]); n++; if(n<A) continue; if(n>A){ int k[5],j=0; for(int i=0;i<5;i++){ int x=0x6400+32*i; k[i]=-1; if(!(G(&m,x)&1)) continue; int e=(p13[i]-G(&m,x+0x13)+18)%18; k[i]=e; int r=(p16[i]-G(&m,x+0x16)+43)%43; if(e>1) odd13++; if(r!=e) odd16++; } for(int i=1;i<5;i++) if(k[i]>=0&&k[0]>=0&&k[i]!=k[0]) upd++; int e=k[1]>=0?k[1]:k[0]; if(e==1) N++; }
    for(int i=0;i<5;i++){ p13[i]=G(&m,0x6413+32*i); p16[i]=G(&m,0x6416+32*i); } if(d0==0xff&&G(&m,0x6381)==0){ printf("6381 falls to 0 at frame %d; fire frames so far %ld\n",n,N); }
    if(n%8192==0&&n>=A) printf("frame %d D%d fire frames %ld\n",n,G(&m,0x6380),N);
    for(int i=0;i<0xC00;i++){ u8 y=m.ram[i]; if(y<lo[i]) lo[i]=y; if(y>hi[i]) hi[i]=y; } pc[m.z.pc.w]++; }
  printf("+13h not falling by 0 or 1 (mod 18): %ld; +16h (mod 43) not in step with +13h: %ld; fires not in step with each other: %ld\n",odd13,odd16,upd);
  printf("cells that change:"); int k=0; for(int i=0;i<0xC00;i++) if(lo[i]!=hi[i]){ k++; if(i>=0x900&&i<0xA80) continue; printf(" %04x:%02x-%02x",0x6000+i,lo[i],hi[i]); } printf("\n%d cells\ninstruction at frame end:",k); for(int i=0;i<70000;i++) if(pc[i]>20) printf(" %04x:%d",i,pc[i]); puts(""); }
