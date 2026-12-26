// demo5: the attract mode with never (0) and always (1) 1B side by side: step of the attract mode with its picture; first picture of the demo in which an object differs; reads by position
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int mode; static long cnt; static int an(void*m,int a);
#define UNMANS an
#include "pm.h"
static M m; static int hist[2][256][4]; static int an(void*m_,int a){ cnt++; return mode?0x1B:0xBF; }
int main(int c,char**v){ rom_load(); static u8 T[2][7000][10]; int st[2]={0},ev[2][60],en[2]={0},es[2][60]; long rd0[2]; for(mode=0;mode<2;mode++){ pm_reset(&m,0xC9); int ps=-1,pm=-1; long pc=0; for(int i=0;i<7000;i++){ pm_step(&m,0,0); int s=MB(&m,0x4E02); if(i>300&&s!=ps&&en[mode]<60){ ev[mode][en[mode]]=i; es[mode][en[mode]++]=s; ps=s; } int p=MB(&m,0x4E00)==1&&MB(&m,0x4E04)==3; if(p&&!st[mode]) st[mode]=i; memcpy(T[mode][i],&MB(&m,0x4D00),10); if(st[mode]&&cnt!=pc&&0) ; pc=cnt; } }
 for(int k=0;k<40;k++) if(ev[1][k]-ev[0][k]!=(k?ev[1][k-1]-ev[0][k-1]:0)) printf("step %02X -> %02X: starts at %d / %d\n",k?es[0][k-1]:0,es[0][k],ev[0][k],ev[1][k]);
 for(int k=0;k<2700;k++) for(int o=0;o<5;o++) if(memcmp(T[0][st[0]+k]+2*o,T[1][st[1]+k]+2*o,2)){ printf("demo: object %d differs first %d pictures (%.1f s) after the start of moving: %02X%02X / %02X%02X\n",o,k,k/60.606,T[0][st[0]+k][2*o],T[0][st[0]+k][2*o+1],T[1][st[1]+k][2*o],T[1][st[1]+k][2*o+1]); static int z; if(++z>6) return 0; } }
