// rdl MOVIE: unmapped reads per frame of play on each level of a board recording (first 25 levels): level, first and last frame, count
#include <stdio.h>
static long cnt; 
#define UNMHOOK(m,a) cnt++
#include "pm.h"
static u8 mv[8000000]; static M m;
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); int n=fread(mv,1,sizeof mv,f)/2; pm_reset(&m,0xCD); int L=0,s=0,a=0,b=0,k=0; for(int i=0;i<n;i++){ long c0=cnt; pm_step(&m,mv[2*i],mv[2*i+1]); int l=MB(&m,0x4E13)+1,pl=i>780&&MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3; if(pl&&l!=L){ if(L) printf("L%d: %d reads, frames %d-%d\n",L,k,a,b); L=l; s=i; a=b=k=0; if(L>22) break; } if(cnt>c0&&L){ if(!k) a=i-s; b=i-s; k+=cnt-c0; } } }
