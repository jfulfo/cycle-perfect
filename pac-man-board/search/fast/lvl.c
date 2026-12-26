// lvl MOVIE DELAY LEVELS: every level of a fixed play from its own first frame with other answers of the unmapped reads (last video byte, fair random byte, always 1B, 1B with chance 1/33): does the same stick play still give the same points without a death?
#include <stdio.h>
#include <stdlib.h>
static double pr=-1; static unsigned long long rs=12345; static int an(void*m,int a){ if(pr<0) return -1; rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return (rs>>12)*(1.0/4503599627370496.0)<pr?0x1B:0xBF; }
#define UNMANS an
#include "pm.h"
static u8 mv[8000000]; static int play(M*m){ return MB(m,0x4E00)==3&&MB(m,0x4E04)==3; }
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); int n=fread(mv,1,sizeof mv,f)/2,D=atoi(v[2]),NL=atoi(v[3]); static M m,s,q; pm_reset(&m,0xCD); for(int i=0;i<D;i++) pm_step(&m,0,0); int L=0,i0=0,wp=0; const char*N[5]={"last byte","1B 1/33","random byte","always 1B","1B half"}; int ok[5]={0},tot=0,same[5]={0}; long rd=0; int nr=0; int l1=0;
 for(int i=0;i<n;i++){ int p=play(&m),l=MB(&m,0x4E13)+1; if(i>700&&p&&!wp&&l!=L){ if(L){ int len=i-i0; long r0=pm_badrd; if(L>=l1){ long rr=pm_badrd-rd; if(rr) nr++; printf("L%d r%ld:",L,rr); for(int k=0;k<5;k++){ U_v=k==0?-2:k==2?-1:0xBF; pr=k==1?1/33.:k==3?1:k==4?.5:-1; q=s; for(int j=i0;j<i;j++) pm_step(&q,mv[2*j],mv[2*j+1]); int g=pm_score(&q,0)==pm_score(&m,0)&&MB(&q,0x4E13)==MB(&m,0x4E13)&&MB(&q,0x4E14)==MB(&m,0x4E14); int e=!memcmp(&MB(&q,0x4D00),&MB(&m,0x4D00),10); ok[k]+=g; printf("%c",g?'+':'-'); } U_v=0xBF; pr=-1; tot++; printf(" "); } } L=l; if(L>NL) break; s=m; i0=i; rd=pm_badrd; } wp=p; pm_step(&m,mv[2*i],mv[2*i+1]); }
 printf("\nlevels %d, with reads %d; same points and no death:",tot,nr); for(int k=0;k<5;k++) printf(" %s %d,",N[k],ok[k]); puts(""); }
