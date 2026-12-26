// chkl PERFECT COIN MINLEVEL MAXLEVEL NR MOVIE... : the levels of each movie (read without waits) played in the board model from the natural first frame of that level (one coin at COIN, PERFECT before), with other answers of the unmapped reads.
// One line per level: points, reads with "never 1B", then for each answer whether points, lives and length stay the same: a always 1B, v last video byte, o last video byte with random zeros turned into ones, r 1B with 1/33 (share of NR runs), h 1B half the time (share of NR runs)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int mode; static unsigned long long rs=88172645463325252ull; static inline unsigned long long xr(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; } static int an(void*m,int a);
#define UNMANS an
#include "pm.h"
static int an(void*m,int a){ if(mode==0) return 0xBF; if(mode==1) return 0x1B; if(mode==2) return pm_lastvideo(m); if(mode==3) return pm_lastvideo(m)|(int)(xr()>>20&xr()>>30&255); if(mode==4) return (xr()>>20)%33?0xBF:0x1B; return xr()>>30&1?0x1B:0xBF; }
#define MX 4000000
#define PLAY(m) (MB(m,0x4E00)==3&&MB(m,0x4E04)==3)
static u8 p[MX][2],b[MX][2]; static M S[24],m,q; static int have[24]; static int at[260],en[260];
static int seg(u8(*b)[2],int n,int*at,int*en){ W_on=0; memset(at,0,260*4); memset(en,0,260*4); pm_reset(&m,0xED); int L=0,wp=0; for(int i=0;i<n;i++){ pm_step(&m,b[i][0],b[i][1]); int pl=PLAY(&m)&&i>400,l=MB(&m,0x4E13)+1; if(pl&&!wp&&l!=L&&!at[l]){ L=l; at[l]=i+1; } if(!pl&&wp&&L&&!en[L]) en[L]=i+1; wp=pl; if(L>23) break; } W_on=1; return L; }
static int run(const M*s,u8(*b)[2],int a,int e,int L,int*pts,long*rd){ q=*s; long r0=pm_badrd; int s0=pm_score(&q,0),lv=MB(&q,0x4E14),f=0; for(int i=a;i<e;i++,f++) pm_step(&q,b[i][0]&15,0); int k=0; while(!PLAY(&q)&&k++<1500) pm_step(&q,0,0),f++; int d=pm_score(&q,0)-s0; *pts=d; *rd=pm_badrd-r0; int ex=(s0<10000&&d+s0>=10000)?1:0; return MB(&q,0x4E13)==L&&MB(&q,0x4E14)>=lv?f:-1; }
int main(int c,char**v){ rom_load(); mode=0; FILE*f=fopen(v[1],"rb"); int n=fread(p,2,MX,f); fclose(f); int C=atoi(v[2]),l0=atoi(v[3]),l1=atoi(v[4]),NR=atoi(v[5]); if(l1>22) l1=22; seg(p,n,at,en); W_on=1; W_p=0; pm_reset(&m,0xCD); int L=0,k=0; for(int i=0;i<200000;i++){ int x=0,y=0,a=i-C; if(a>=0&&a<8) x=COIN1; if(a>=28&&a<36) y=START1; if(L&&at[L]+k<en[L]) x|=p[at[L]+k++][0]&15; pm_step(&m,x,y); if(i>C&&PLAY(&m)&&MB(&m,0x4E13)==L){ L++; k=0; S[L]=m; have[L]=1; if(L>=l1) break; } }
 static int A[260],E[260]; for(int a=6;a<c;a++){ f=fopen(v[a],"rb"); if(!f) continue; n=fread(b,2,MX,f); fclose(f); seg(b,n,A,E); for(L=l0;L<=l1;L++) if(A[L]&&E[L]&&have[L]){ int pt,pt2; long r,r2; mode=0; int z=run(&S[L],b,A[L],E[L],L,&pt,&r); if(z<0) continue; int ok[6]={0}; for(mode=1;mode<6;mode++){ int R=mode<3?1:NR; for(int j=0;j<R;j++){ ok[mode]+=run(&S[L],b,A[L],E[L],L,&pt2,&r2)==z&&pt2==pt; if(!r) { ok[mode]=R; break; } } } printf("L%d pts %d reads %ld a%d v%d o%d r%d h%d of %d frames %d %s\n",L,pt,r,ok[1],ok[2],ok[3],ok[4],ok[5],NR,z,v[a]); fflush(stdout); } } }
