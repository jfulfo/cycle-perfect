// l256r MOVIE: board recording; from the first frame of level 256 on with other answers of the unmapped reads: score at the end; reads per life
#include <stdio.h>
#include <stdlib.h>
static int mode; static long cnt; static unsigned long long rs=88172645463325252ull; static unsigned long long xr(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; } static int an(void*m,int a);
#define UNMANS an
#include "pm.h"
static int an(void*m,int a){ cnt++; if(mode==0) return 0xBF; if(mode==1) return 0x1B; if(mode==2) return pm_lastvideo(m); if(mode==3) return pm_lastvideo(m)|(int)(xr()>>20&xr()>>30&255); if(mode==4) return (xr()>>20)%33?0xBF:0x1B; return xr()>>30&1?0x1B:0xBF; }
static u8 mv[8000000]; static M m,s;
int main(int c,char**v){ rom_load(); mode=0; FILE*f=fopen(v[1],"rb"); int n=fread(mv,1,sizeof mv,f)/2,i; pm_reset(&m,0xCD); for(i=0;i<n;i++){ pm_step(&m,mv[2*i],mv[2*i+1]); if(MB(&m,0x4E13)==255) break; } i++; s=m; int a=i; for(mode=0;mode<6;mode++) for(int r=0;r<(mode<3?1:8);r++){ m=s; long c0=cnt; int lv=99,sc=0; if(!mode) printf("reads at each life:"); for(i=a;i<n;i++){ pm_step(&m,mv[2*i],mv[2*i+1]); if(MB(&m,0x4E00)==3) sc=pm_score(&m,0); if(MB(&m,0x4E14)!=lv&&!mode){ lv=MB(&m,0x4E14); printf(" life %d:%ld@%d",lv,cnt-c0,sc); } } printf("\nmode %d score %d reads %ld",mode,sc,cnt-c0); } puts(""); }
