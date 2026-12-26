// cls MOVIE FROM : walking class = (x + (620F==1)) & 1 while on the ground; prints every change, and points / position at some frames
#include "dk.h"
#include "movie.h"
static int bcd(M*m){ int a=0; for(int i=2;i>=0;i--){ int b=G(m,0x60B2+i); a=a*100+(b>>4)*10+(b&15); } return a; }
int main(int c,char**v){ rom_load(); static M m; dk_reset(&m,0x80); FILE*h=fopen(v[1],"rb"); u8 q[2]; long f=0,from=atol(v[2]),tot=0; int p=-1,last=0,big=0; while(fread(q,1,2,h)==2){ mv_fr(&m,0,q[0],q[1]); f++; if(f==from) last=bcd(&m); if(f<from) continue; int s=bcd(&m); tot+=(s-last+1000000)%1000000; last=s; int air=G(&m,0x6216)||G(&m,0x621E); if(air) continue; int k=(G(&m,0x6203)+(G(&m,0x620F)==1))&1; if(k!=p){ printf("frame %ld class %d (x %02x, last jump from %02x)\n",f,k,G(&m,0x6203),G(&m,0x620B)); p=k; } if(f>=870000&&(G(&m,0x601A)&31)==0&&big<f){ big=f+3000; printf("frame %ld points %ld, still to win %ld in %ld frames, x %02x D%d\n",f,tot,2000000-tot,919146-f,G(&m,0x6203),G(&m,0x6380)); } } }
