// one MOVIE STEP [OFFSET]: recording with exactly ONE answer 1B, at read OFFSET, OFFSET+STEP, ... (rest never 1B). Compared with the run without any: state right after the scene, start of play of the next level, state just before the event on level 9, total
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static long cnt,one=-1; static int an(void*m,int a);
#define UNMANS an
#include "pm.h"
static int an(void*m_,int a){ return cnt++==one?0x1B:0xBF; }
static u8 mv[8000000]; static M m,sn[8],st[8],ev,q; static int fs[8],sr[9],fp[8],ns,N; static unsigned long long *H; static int EVF=53875;
static unsigned long long hs(M*m){ unsigned long long h=1469598103934665603ull; const unsigned long long*p=(void*)m->mem; for(int i=0;i<(int)sizeof m->mem/8;i++) h=(h^p[i])*1099511628211ull,h^=h>>29; const u8*z=(void*)&m->z; for(int i=0;i<(int)sizeof m->z;i++) h=(h^z[i])*1099511628211ull; return (h^m->cyc)*1099511628211ull; }
static int play(M*m){ return MB(m,0x4E00)==3&&MB(m,0x4E04)==3; }
static int diff(M*a,M*b,char*s){ int n=0; *s=0; for(int i=0;i<(int)sizeof a->mem;i++) if(a->mem[i]!=b->mem[i]){ if(n++<14) sprintf(s+strlen(s)," %04X:%02X>%02X",0x4000+i,b->mem[i],a->mem[i]); } return n; }
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); N=fread(mv,1,sizeof mv,f)/2; H=malloc(8*(N+1)); pm_reset(&m,0xC9); long pc=0; int wp=0,pl=0,open=0; long full=0; for(int i=0;i<N;i++){ static M b; b=m; pm_step(&m,mv[2*i],mv[2*i+1]); if(i>800&&cnt>pc&&!open){ sn[ns]=b; fs[ns]=i; sr[ns]=pc; open=1; } pc=cnt; int p=play(&m); if(p&&!wp&&open){ st[ns]=m; fp[ns]=i; ns++; open=0; } wp=p; if(i==EVF) ev=m; H[i]=hs(&m); if(MB(&m,0x4E00)==3) full=pm_score(&m,0); }
 sr[ns]=cnt; printf("run without: score field at the end %ld; scenes %d, reads",full,ns); for(int s=0;s<ns;s++) printf(" %d (picture %d, play from %d)",sr[s+1]-sr[s],fs[s],fp[s]); puts("");
 int S=atoi(v[2]); for(int k=c>3?atoi(v[3]):0;k<sr[ns];k+=S){ int s=0; while(k>=sr[s+1]) s++; q=sn[s]; cnt=sr[s]; one=k; long sc=0; int same=-1,p0=-1,wp=0,lv=0; char d1[400]="",d2[400]=""; int n1=0,n2=0,c1=0,c2=0; int up=0; if(getenv("QU")&&s>1) continue; for(int i=fs[s];i<(getenv("QU")?EVF+30:N);i++){ pm_step(&q,mv[2*i],mv[2*i+1]); if(cnt>k&&hs(&q)==H[i]){ same=i; break; } int p=play(&q); if(p&&!wp&&p0<0){ p0=i; c1=q.cyc-st[s].cyc; n1=diff(&q,&st[s],d1); } wp=p; if(i==EVF&&s<2){ c2=q.cyc-ev.cyc; n2=diff(&q,&ev,d2); } if(MB(&q,0x4E00)==3){ sc=pm_score(&q,0); lv=MB(&q,0x4E13)+1; if(i>EVF+8&&s<2&&!up) up=sc>=140000?1:-1; } }
   printf("read %d scene %d: ",k,s+1); if(same>=0) printf("same state again after %d pictures\n",same-fs[s]); else printf("play %+d, clock %+d, %d bytes%s | before event clock %+d, %d bytes%s | gain %s | last score %ld level %d\n",p0-fp[s],c1,n1,d1,c2,n2,d2,up>0?"yes":up<0?"no":"-",sc,lv); fflush(stdout); } }
