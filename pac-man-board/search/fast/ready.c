// ready MOVIE: for every level the frame at which play begins and the frames at which the sign READY! (tiles 4252h..) goes and the first joystick read of play
#include <stdio.h>
#include <stdlib.h>
#include "pm.h"
static u8 mv[8000000]; static M m;
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); int n=fread(mv,1,sizeof mv,f)/2; pm_reset(&m,strtol(v[2],0,16)); int wp=0,wr=0,rf=0; int h[40]={0}; for(int i=0;i<n;i++){ pm_step(&m,mv[2*i],mv[2*i+1]); int p=MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3, r=0; for(int a=0x4180;a<0x4300;a+=32) if(MB(&m,a+0x12)==0x52||MB(&m,a+0x14)==0x52) r=1; if(wr&&!r) rf=i; if(p&&!wp&&i>400){ if(MB(&m,0x4E13)<4) printf("level %d play at %d, READY gone at %d\n",MB(&m,0x4E13)+1,i,rf); int d=i-rf; if(d>=0&&d<40) h[d]++; else h[39]++; } wp=p; wr=r; } for(int i=0;i<40;i++) if(h[i]) printf("lag %d: %d levels\n",i,h[i]); }
