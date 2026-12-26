// evt LEVEL MOVIE...: every energizer frame of the level's play: T for the sticks none/up/left/right/down (held in the last 6 frames), without and with wait states (both parities)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vector>
#include "play.h"
#include "conv.h"
#include "hrule.h"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); const void*o_start(int lev); void o_ref(int lev,const u8*in,int n,u8*r); void w_init(void); int w_sticks(const void*start,int par,const u8*in,int n,int tail,const u8*ref,int*t,int*past,int*lag); void o_sticks(int lev,const u8*in,int n,int tail,int*t,int*past); }
int main(int c,char**v){ o_init(); w_init(); int L=atoi(v[1]); static G g; static S st; static Tab T; static u8 in[400000]; for(int a=2;a<c;a++){ int n=o_seed(v[a],L,&g,in,400000); if(n<0||!toS(g,st)){ printf("%s no\n",v[a]); continue; } mktab(T,g); S s=st; Ev e; int ea=0; printf("%s\n",v[a]); for(int f=0;f<n&&s.dots<244;f++){ if(step(s,&T,in[f]&15,e)) break; if(e.eat) ea++; if(!e.en||f<10) continue; int m=e.ways&255; int t[5],p[5],lg; u8 rf[11]; o_sticks(L,in,f+1,6,t,p); o_ref(L,in,f+1,rf); printf(ghoston(s,&T,in[f]&15)?" GHOST":" -"); printf(" n %d half %d tasks %d ways %d%d%d%d ghost steps %d Pac-Man %d dots %d eaten %d | T",f+1,e.half,e.t0,m&3,m>>2&3,m>>4&3,m>>6&3,e.mv,e.pm,s.dots,ea); for(int k=0;k<5;k++) printf(" %d",t[k]); for(int pr=0;pr<2;pr++){ int sm=w_sticks(o_start(L),pr,in,f+1,6,rf,t,p,&lg); printf(" | w%d%s%s",pr,sm?"":" OTHER PATH",lg?" LAG":""); for(int k=0;k<5;k++) printf(" %d",t[k]); } puts(""); } } }
