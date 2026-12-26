// fhash MOVIE STEP : the same hash as "bin/board ROMDIR MOVIE hash STEP", from the search emulator in the fixed-wait model
#include "dk.h"
#include "movie.h"
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); int S=atoi(v[2]); static M m; dk_reset(&m,0x80); u8 b[2]; long n=0; u64 h=14695981039346656037ull; int more=fread(b,1,2,f)==2; while(more){ mv_fr(&m,0,b[0],b[1]); n++; for(int a=0;a<0xB00;a++) h=(h^m.ram[a])*1099511628211ull; for(int a=0;a<0x400;a++) h=(h^m.vid[a])*1099511628211ull; more=fread(b,1,2,f)==2; if(n%S==0||!more) printf("frame %ld hash %016lx\n",n,h); } }
