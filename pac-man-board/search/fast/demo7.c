// demo7 MODE [SEED]: the chase before the demo: when each ghost is eaten (4DA4), figures' px = 240 - X
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int mode; static unsigned long long rs=88172645463325252ull; static unsigned long long xr(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; } static int an(void*m,int a);
#define UNMANS an
#include "pm.h"
static int an(void*m_,int a){ return mode==0?0xBF:mode==1?0x1B:mode==2?pm_lastvideo(m_):mode==6?(int)(xr()>>20&255):mode==4?((xr()>>20)%33?0xBF:0x1B):(xr()>>30&1?0x1B:0xBF); }
static M m; int main(int c,char**v){ rom_load(); mode=atoi(v[1]); for(int i=0;i<10*atoi(c>2?v[2]:"1");i++) xr(); pm_reset(&m,0xC9); int pe=0,t0=0,pd=0,blue=0; for(int i=0;i<1700;i++){ pm_step(&m,0,0); if(i<900) continue; int P=240-MB(&m,0x4D09); if(!t0&&MB(&m,0x4E02)==0x1E&&P<=230) { t0=i; printf("mode %d: Pac-Man enters at %d;",mode,i); } if(MB(&m,0x4DA6)&&!blue){ blue=1; printf(" turns at +%d (px %d; red %d pink %d cyan %d orange %d);",i-t0,P,240-MB(&m,0x4D01),240-MB(&m,0x4D03),240-MB(&m,0x4D05),240-MB(&m,0x4D07)); } int e=MB(&m,0x4DA4); if(e&&!pe) printf(" eats %d at +%d px %d;",e,i-t0,P); pe=e; int d=MB(&m,0x4E02)==0x23; if(d&&!pd) printf(" film ends +%d px %d\n",i-t0,P); pd=d; } }
