// look FILE FROM TO STEP: prints the state along a movie
#ifndef FIXED // -DFIXED: the fixed-wait model (DMA wait always 8n+4 cycles, no sound processor)
#define WITH_SND
#endif
#include "dk.h"
#include "movie.h"
static M m; int main(int c,char**v){ rom_load(); dk_reset(&m,0x80); FILE*f=fopen(v[1],"rb"); int A=atoi(v[2]),B=atoi(v[3]),S=atoi(v[4]),n=0; u8 b[2]; while(fread(b,1,2,f)==2){ mv_fr(&m,0,b[0],b[1]); n++; if(n>=A&&n<=B&&(n-A)%S==0){ printf("%d in %02x score %02x%02x%02x t %d D%d fc %02x rng %02x cnt %02x | J %02x,%02x air %d c%02x lad %d |",n,b[0],G(&m,0x60B4),G(&m,0x60B3),G(&m,0x60B2),G(&m,0x62B1),G(&m,0x6380),G(&m,0x601A),G(&m,0x6018),G(&m,0x6019),G(&m,0x6203),G(&m,0x6205),G(&m,0x6216),G(&m,0x6214),G(&m,0x6215)); for(int i=0;i<5;i++){ int b=0x6400+32*i; if(G(&m,b)&1) printf(" %02x,%02x(%02x) d%x f%x/%02x r%02x s%d w%d h%d;",G(&m,b+3),G(&m,b+5),G(&m,b+15),G(&m,b+13),G(&m,b+0x19),G(&m,b+0x1C),G(&m,b+0x16),G(&m,b+0x18),G(&m,b+9),G(&m,b+10)); } puts(""); } } }
