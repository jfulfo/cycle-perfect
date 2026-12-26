// score MOVIE FROM: from power-on, nothing changed: every change of the score from input FROM on, own emulator
#include "pm.h"
#include <stdlib.h>
static u8 b[400000][2]; int main(int c,char**v){ rom_load(); static M m; FILE*f=fopen(v[1],"rb"); int n=fread(b,2,400000,f),A=atoi(v[2]),l=-1; pm_reset(&m,c>3?strtol(v[3],0,16):0xED); for(int i=0;i<n;i++){ pm_step(&m,b[i][0],b[i][1]); int s=pm_score(&m,0); if(i>=A&&s!=l) printf(" %d:%d",i,s); l=s; } printf(" | level %d players %d credits %02x lives %d\n",MB(&m,0x4E13)+1,MB(&m,0x4E70)+1,MB(&m,0x4E6E),MB(&m,0x4E14)); }
