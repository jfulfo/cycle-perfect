// rel FILE.in : replays a movie from power-on and reports everything that matters for the claim "no release":
// every write to 62B1 (with the PC), 6386, 62B0, 6380, 6200=0, 600A during play, and every test of bit 0 of 6019 at 2C3C.
#ifndef FIXED // -DFIXED: the fixed-wait model (DMA wait always 8n+4 cycles, no sound processor)
#define WITH_SND
#endif
#include "z80.h"
static void wr(void*m,u16 a,u8 v); static void rd(void*m,u16 a);
#define WRHOOK(a) wr(m,a,v)
#define RDHOOK(a) rd(m,a)
#include "dk.h"
#include "movie.h"
static M m; static int n,q,play,asks,ones,zeros,last=-1,gap,verb; static long pts;
static int bcd(M*m){ int a=0; for(int i=2;i>=0;i--){ int b=G(m,0x60B2+i); a=a*100+(b>>4)*10+(b&15); } return a; }
static void rd(void*p,u16 a){ M*m=p; if(a==0x6019&&m->z.pc.w>=0x2C3C&&m->z.pc.w<=0x2C40){ asks++; if(G(m,0x6019)&1) ones++; else zeros++; } }
static void wr(void*p,u16 a,u8 v){ M*m=p; if(G(m,0x600A)!=0x0C) return; int o; if(a>=0x6000&&a<0x6C00) o=m->ram[a-0x6000]; else return;
  if(a==0x62B1){ printf("frame %d: 62B1 %d -> %d by the instruction before %04X, frame counter & 1F = %02x, difficulty %d, points %ld; since the last one: %d frames, bit asked %d times, %d ones\n",n,o,v,m->z.pc.w,G(m,0x601A)&31,G(m,0x6380),pts,last<0?0:n-last,asks,ones); if(last>=0&&n-last>gap) gap=n-last; last=n; asks=ones=zeros=0; }
  if((a==0x6386||a==0x62B0||a==0x6380||a==0x6200||a==0x6228||a==0x600A)&&o!=v) printf("frame %d: %04X %02x -> %02x (PC %04X) points %ld\n",n,a,o,v,m->z.pc.w,pts); }
int main(int c,char**v){ rom_load(); dk_reset(&m,0x80); FILE*f=fopen(v[1],"rb"); u8 b[2]; int s=0; while(fread(b,1,2,f)==2){ n++; mv_fr(&m,0,b[0],b[1]); int t=bcd(&m); static int on; if(!on){ if(G(&m,0x6005)==3&&G(&m,0x600A)==0x0C) on=1; } else if(t!=s) pts+=(t-s+1000000)%1000000; s=t; }
  printf("end frame %d: mode %02x lives %d timer %d points %ld shown %06d; frames without release since the last one %d (%.1f s), bit asked %d times: %d ones; masked interrupts %u, bad reads %u\n",n,G(&m,0x600A),G(&m,0x6228),G(&m,0x62B1),pts,s,n-last,(n-last)/60.606,asks,ones,m.lag,dk_badread); }
