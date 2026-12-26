// tun2 MOVIE DIP LEVEL PLAYS SEEDS: random stick from the start of a level; every tunnel crossing of a ghost that stays in one state, forked per rule; table by direction and state: pictures from completely gone to first seen, whole tunnel (32 pixels inside one edge to 32 inside the other)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int mode; static long cnt; static unsigned long long rs=88172645463325252ull,r2=1234567891234567ull; static unsigned long long xr(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; } static int an(void*m,int a);
static unsigned long long yr(void){ r2^=r2<<13; r2^=r2>>7; r2^=r2<<17; return r2; }
#define UNMANS an
#include "pm.h"
static M st,m,q; static int an(void*m_,int a){ cnt++; return mode==0?0xBF:mode==1?0x1B:mode==2?pm_lastvideo(m_):mode==4?((xr()>>20)%33?0xBF:0x1B):mode==6?(int)(xr()>>20&255):(xr()>>30&1?0x1B:0xBF); }
#define GX(m,g) MB(m,0x4D01+2*(g))
#define GY(m,g) MB(m,0x4D00+2*(g))
static u8 mv[8000000]; static long H[2][3][7][3][400]; static int N[2][3]; static long RH[7][2][32],TH[7][2][32];
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); int n=fread(mv,1,sizeof mv,f)/2,LV=atoi(v[3]),P=atoi(v[4]),SD=atoi(v[5]); W_on=0; pm_reset(&m,strtol(v[2],0,16)); int i; for(i=0;i<n;i++){ pm_step(&m,mv[2*i],mv[2*i+1]); if(i>400&&MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3&&MB(&m,0x4E13)+1==LV) break; } st=m; W_on=1; W_p=0;
 static int S[30000]; for(int p=0;p<P;p++){ m=st; int inn[4]={0}; int d=2; for(int k=0;k<6000;k++){ int J[4]={1,2,4,8}; if(!(yr()>>20&15)) d=J[yr()>>30&3]; S[k]=d; } for(int k=0;k<6000;k++){ mode=0; pm_step(&m,S[k],0); if(MB(&m,0x4E04)!=3) break; 
  for(int g=0;g<4;g++){ int x=GX(&m,g),y=GY(&m,g); int t=y==0x7C&&(x>=0xD0||x<=0x30); if(!t){ inn[g]=0; continue; } if(inn[g]) continue; inn[g]=1; int left=x>128,s0=MB(&m,0x4DAC+g)?2:MB(&m,0x4DA7+g)?1:0; int ok0=0;
   for(int md=0;md<7;md++){ if(md==3) continue; for(int s=0;s<(md>=4?SD:1);s++){ mode=md; q=m; long pc=cnt; int A=-1,B=-1,C=-1,far=0; for(int z=k+1;z<k+700&&z<6000;z++){ pm_step(&q,S[z],0); int X=GX(&q,g); if(cnt!=pc){ RH[md][left][(X>>3)]+=cnt-pc; pc=cnt; } TH[md][left][X>>3]++; int s1=MB(&q,0x4DAC+g)?2:MB(&q,0x4DA7+g)?1:0; if(MB(&q,0x4E04)!=3||GY(&q,g)!=0x7C||s1!=s0) break; far=left?X<128:X>128; int nd=left?240-X:X-16,pp=left?X-16:240-X; if(!far&&nd<=-7&&A<0) A=z; if(far&&A<0) A=z; if(far&&pp>=-6&&B<0) B=z; if(!far&&nd>32) break; if(far&&pp>=32){ C=z-k; break; } }
      if(C<0) break; if(md==0) ok0=1,N[left][s0]++; if(!ok0) break; H[left][s0][md][0][B-A]++; H[left][s0][md][1][C<400?C:399]++; } if(md==0&&!ok0) break; } } } }
 const char*D[2]={"to the right","to the left"},*Q[3]={"normal","blue","eyes"},*R[7]={"never 1B","always 1B","last video byte","","1B 1 in 33","1B half","random byte"}; for(int md=0;md<2;md++) for(int l=0;l<2;l++){ printf("mode %d %s:",md,l?"left":"right"); for(int k=0;k<32;k++) if(RH[md][l][k]) printf(" %02X:%ld/%ld",k*8,RH[md][l][k],TH[md][l][k]); puts(""); } return 0; for(int l=0;l<2;l++) for(int s=0;s<3;s++) if(N[l][s]){ printf(" %s, %s: %d crossings\n",D[l],Q[s],N[l][s]); for(int md=0;md<7;md++) if(md!=3){ printf("   %-16s",R[md]); for(int w=0;w<2;w++){ long t=0; int a=-1,b=0; double av=0; for(int k=0;k<400;k++) if(H[l][s][md][w][k]){ if(a<0) a=k; b=k; t+=H[l][s][md][w][k]; av+=(double)k*H[l][s][md][w][k]; } printf(" %s %d-%d (mean %.1f)",w?"whole":"gone->seen",a,b,t?av/t:0); } puts(""); } } }
