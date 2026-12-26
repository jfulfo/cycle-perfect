// awards IN FROM : what was awarded after frame FROM, one line: points n100 n300 other | frame counter, difficulty, Jumpman, score and high score at the end
#ifndef FIXED
#define WITH_SND
#endif
#include "dk.h"
#include "movie.h"
static int bcd(M*m,int b){ int a=0; for(int i=2;i>=0;i--){ int q=G(m,b+i); a=a*100+(q>>4)*10+(q&15); } return a; }
int main(int c,char**v){ rom_load(); static M m; dk_reset(&m,0x80); FILE*f=fopen(v[1],"rb"); long A=atol(v[2]),n=0,p=0; int a=0,b=0,o=0,l=0,t=0; u8 q[2]; while(fread(q,1,2,f)==2){ mv_fr(&m,0,q[0],q[1]); n++; int s=bcd(&m,0x60B2),d=(s-l+1000000)%1000000; l=s; if(n==A) t=G(&m,0x62B1); if(n<=A||!d) continue; p+=d; if(d==100) a++; else if(d==300) b++; else o++; }
  printf("%ld %d %d %d frame %ld counter %02x D%d J %02x score %06d high %06d timer %d->%d lives %d\n",p,a,b,o,n,G(&m,0x601A),G(&m,0x6380),G(&m,0x6203),bcd(&m,0x60B2),bcd(&m,0x60B8),t,G(&m,0x62B1),G(&m,0x6228)); }
