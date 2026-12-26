// coal FRAMES MOVIE: does the state forget the clock of the first fetch (L) and the RAM content at power-on?
static unsigned char wrt[0x1000]; static long rbw; static unsigned short rbwa[8];
#define WRHOOK(m,a,v) do{ if(((a)&0x7fff)>=0x4000&&((a)&0x5fff)<0x5000) wrt[(a)&0xfff]=1; }while(0)
#define RDHOOK(m,a) do{ if(((a)&0x7fff)>=0x4000&&((a)&0x5fff)<0x5000&&(((a)&0xfff)<0x800||((a)&0xfff)>=0xC00)&&!wrt[(a)&0xfff]){ if(rbw<8) rbwa[rbw]=a; rbw++; } }while(0)
#define UNMHOOK(m,a) if(0)
#include "pm.h"
static u8 mv[8000000]; static M w[40];
static int same(M*a,M*b){ return !memcmp(a->mem,b->mem,0x800)&&!memcmp(a->mem+0xC00,b->mem+0xC00,0x380); }
int main(int c,char**v){ rom_load(); int N=atoi(v[1]); FILE*f=fopen(v[2],"rb"); int n=fread(mv,1,sizeof mv,f)/2; fclose(f); u64 r=5;
  for(int k=0;k<40;k++){ pm_reset(w+k,0xCD); w[k].cyc=(k%10)-2; if(k>=10) for(int i=0;i<0x1000;i++){ r=r*6364136223846793005ULL+1; w[k].mem[i]=r>>40; } w[k].z.af.w=r>>8; w[k].z.sp.w=r>>24; w[k].z.hl.w=r>>30; w[k].vec=r>>50; }
  for(int k=0;k<40;k++){ memset(wrt,0,sizeof wrt); long b0=rbw; for(int i=0;i<N;i++) pm_step(w+k,mv[2*i],mv[2*i+1]); if(k<1||k==39) printf("run %d: RAM bytes read before written %ld (%04X)\n",k,rbw-b0,rbwa[0]); }
  int g=0; for(int k=0;k<40;k++){ int j=0; while(!same(w+j,w+k)||w[j].cyc!=w[k].cyc) j++; if(j==k) g++; printf("%d:%d(%d) ",k,j,w[k].cyc); } printf("\nafter %d frames: %d different states among 40 starts (first number = run, second = first run with the same RAM and cycle)\n",N,g); }
