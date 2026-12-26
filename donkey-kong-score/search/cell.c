// cell IN ADDR... : value of memory cells at the end of a movie (fixed-wait model), decimal
#include "dk.h"
#include "movie.h"
int main(int c,char**v){ rom_load(); static M m; dk_reset(&m,0x80); FILE*f=fopen(v[1],"rb"); u8 q[2]; while(fread(q,1,2,f)==2) mv_fr(&m,0,q[0],q[1]); for(int i=2;i<c;i++) printf("%d ",G(&m,strtol(v[i],0,16))); puts(""); }
