// The emulator, model2.h and the random player, for the comparisons (include path: pacman-emulator). Build with gcc.
#include "bot.h"
#include <time.h>
u8*o_rom=ROM,*o_col=COL; void o_init(void){ rom_load(); } u32 o_size(void){ return sizeof(G); }
static u8 mv[4000000][2]; static int mn; static M m; static int at;
long o_movie(const char*fn,int from,int level,int*frame,G*g){ if(!mn){ FILE*f=fopen(fn,"rb"); if(!f) return 0; mn=fread(mv,2,4000000,f); fclose(f); pm_reset(&m,0xED); at=0; } if(from<at){ pm_reset(&m,0xED); at=0; } for(;at<mn;){ pm_step(&m,mv[at][0],mv[at][1]); at++; if(at>from&&at>1000&&MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3&&(!level||MB(&m,0x4E13)==level-1)){ g_load(g,&m); *frame=at; return MB(&m,0x4E13)+1; } } return 0; }
// one play of the random player; n: frames played
int o_play(G*g,u32 seed,int frames,int*n){ brs=seed; int gr=brnd()&15,d=J_L; EV e; for(int f=0;f<frames;f++){ if(f%4==0) d=bpolicy(g,d,gr); if(gframe(g,d,&e)){ *n=f+1; return 1; } } *n=frames; return 0; }
double o_speed(const G*g0,u32 seed,int frames,int copies,long*total){ struct timespec a,b; clock_gettime(CLOCK_THREAD_CPUTIME_ID,&a); long t=0; for(int i=0;i<copies;i++){ G g=*g0; int n; o_play(&g,seed+i*2654435761u|1,frames,&n); t+=n; } clock_gettime(CLOCK_THREAD_CPUTIME_ID,&b); *total=t; return b.tv_sec-a.tv_sec+(b.tv_nsec-a.tv_nsec)*1e-9; }
