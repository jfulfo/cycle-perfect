// ans MOVIE MODE SEED [DIP [L]]: a board recording with one rule for the unmapped reads: 0 never 1B, 1 always 1B, 2 last video byte, 3 last video byte with random zeros turned into ones, 4 1B with 1/33, 5 1B half the time. Score in play at the end, level, reads, answers 1B.
#include <stdio.h>
#include <stdlib.h>
static int mode; static long cnt,c1b; static unsigned long long rs; static unsigned long long xr(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; } static int an(void*m,int a);
#define UNMANS an
#include "pm.h"
static int an(void*m,int a){ int q=mode==0?0xBF:mode==1?0x1B:mode==2?pm_lastvideo(m):mode==3?pm_lastvideo(m)|(int)(xr()>>20&xr()>>30&255):mode==4?((xr()>>20)%33?0xBF:0x1B):(xr()>>30&1?0x1B:0xBF); cnt++; c1b+=q==0x1B; return q; }
static u8 mv[8000000]; static M m;
int main(int c,char**v){ rom_load(); mode=atoi(v[2]); rs=88172645463325252ull+atoll(v[3])*0x9E3779B97F4A7C15ull; for(int i=0;i<20;i++) xr(); FILE*f=fopen(v[1],"rb"); int n=fread(mv,1,sizeof mv,f)/2; pm_reset(&m,c>4?strtol(v[4],0,16):0xCD); m.cyc=(c>5?atoi(v[5]):3)-3; int sc=0,lv=0,b9=0,ro=0,ps=0; for(int i=0;i<n;i++){ pm_step(&m,mv[2*i],mv[2*i+1]); if(MB(&m,0x4E00)==3){ int s=pm_score(&m,0); if(s-ps>9000&&s-ps<11000) b9++; if(s<ps-900000) ro++; ps=s; sc=s; lv=MB(&m,0x4E13)+1; } } printf("mode %d seed %s dip %s L %s: total %d, level %d, jumps of 10,000: %d, reads %ld, 1B %ld\n",mode,v[3],c>4?v[4]:"CD",c>5?v[5]:"3",ro*1000000+sc,lv,b9,cnt,c1b); }
