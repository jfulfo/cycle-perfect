// Beam search for points on the first screen, on the emulator that matches MAME 0.289. Nothing is poked.
// usage: grow IN|- OUT FRAMES WIDTH THREADS SEED FLOOR
//  IN  = movie prefix (2 bytes per frame from power-on) or - for a new game; FLOOR = states in which the bonus timer 62B1 is below FLOOR are dropped
#ifndef FIXED // -DFIXED: the fixed-wait model (DMA wait always 8n+4 cycles, no sound processor)
#define WITH_SND
#endif
#include <omp.h>
#include <time.h>
#include "dk.h"
#include "movie.h"
#define STEP 4
#define NA 9
static const u8 ACT[NA][STEP]={{0,0,0,0},{1,1,1,1},{2,2,2,2},{4,4,4,4},{8,8,8,8},{16,0,0,0},{17,1,1,1},{18,2,2,2},{0,0,1,2}};
static inline u64 mx(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static int bcd(M*m){ int a=0; for(int i=2;i>=0;i--){ int b=G(m,0x60B2+i); a=a*100+(b>>4)*10+(b&15); } return a; }
static int FLOOR;
static const int PV[6]={0,100,300,500,500,500};
// potential in points: fires near Jumpman on the same level and calm; only a guide for the search
static int WD=2;
static int FB=0,ZB=70,SB=150,SW=25;
static int pot(M*m){ int jx=G(m,0x6203),my=G(m,0x6205),air=G(m,0x6216)!=0,z=0,sum=0; if(air) my=0xF0-((0xF0-my)/33)*33; int gy=air?G(m,0x620C):my; (void)gy;
  for(int i=0;i<5;i++){ int b=0x6400+32*i; if(!(G(m,b)&1)) continue; if(G(m,b+0x18)==1){ sum-=60; continue; } int fx=G(m,b+3),fy=G(m,b+0x0F),dx=abs(fx-jx),dy=abs(fy-G(m,0x6205)); if(air) dy=dy>18?dy-18:0; else dy=dy>5?dy-5:0; int d=dx+3*dy; if(d>150) d=150; int e=d>20?d-20:0; sum-=e*WD;
    int fr=G(m,b+0x19)==2; int still=(fr&&G(m,b+0x0D)==0)||G(m,b+0x1C); if(dy==0&&dx<=21&&dx>=7) z++; if(still) sum+=SB*(130-e)/130+((dy==0&&dx>=8&&dx<=20)?SB/2:0); else if(fr) sum+=SW*(130-e)/130; }
  if(FB) sum-=FB*((0xF0-(air?G(m,0x620C):G(m,0x6205)))/24);
  return sum/2+PV[z]*ZB/100; }
typedef struct { int par; u8 act; } Lk;
typedef struct { M m; int pts,last,par; u8 act; int h; } Nd;

static int cmpd(const void*x,const void*y){ u64 a=*(u64*)x,b=*(u64*)y; return a<b?1:a>b?-1:0; }
static Nd*A,*C; static int NT,*ord,*pick; static u64*sk,*ht; static u16 cell[1<<16]; static u8*ac; static Lk**lk;
#define SM ((1u<<20)-1)
// one segment of L layers from s; returns layers reached (<L if the beam died) and fills ac[1..]
static int seg(const M*s0,int pts,int W,int L,u64 seed){ int na=1,d; A[0].m=*s0; A[0].pts=pts; A[0].last=bcd((M*)s0); for(d=1;d<=L;d++){
    #pragma omp parallel for num_threads(NT) schedule(dynamic,4)
    for(int i=0;i<na;i++){ M*s=&A[i].m; int air=G(s,0x6216)==1||G(s,0x621E)>1,lad=G(s,0x6215),ham=G(s,0x6217)==1; for(int a=0;a<NA;a++){ Nd*o=&C[i*NA+a]; o->h=-(1<<30); if(air&&a>2) continue; if(lad&&(a==1||a==2||(a>4&&a<8))) continue; if(ham&&a>4&&a<8) continue; o->m=*s; int bad=0; for(int f=0;f<STEP;f++){ o->m.in0=ACT[a][f]; o->m.in2=0; dk_frame(&o->m); if(G(&o->m,0x600A)!=0x0C||!G(&o->m,0x6200)){ bad=1; break; } } if(bad||G(&o->m,0x62B1)<FLOOR) continue;
        int sc=bcd(&o->m); o->pts=A[i].pts+(sc-A[i].last+1000000)%1000000; o->last=sc; o->par=i; o->act=a; o->h=o->pts+pot(&o->m); } }
    int nk=0; for(int j=0;j<na*NA;j++) if(C[j].h>-(1<<30)) sk[nk++]=((u64)(u32)(C[j].h*8+(1<<29)+(int)(mx(seed*7919+d*65537ull+j)%160))<<32)|j; if(!nk) return d-1;
    qsort(sk,nk,8,cmpd); memset(cell,0,sizeof cell); memset(ht,0,8L<<20); int nb=0,K=W/24+2; lk[d]=malloc(W*sizeof(Lk));
    for(int q=0;q<nk&&nb<W;q++){ int j=sk[q]&0xffffffff; Nd*o=&C[j]; M*m=&o->m; u64 k=0; for(int i=0;i<5;i++){ int b=0x6400+32*i; k=mx(k^(G(m,b+3)|G(m,b+5)<<8|G(m,b+0x0D)<<16|(u64)G(m,b+0x16)<<24)); } k=mx(k^(G(m,0x6203)|G(m,0x6205)<<8|G(m,0x6018)<<16|(u64)G(m,0x6019)<<24|(u64)(G(m,0x6216))<<32)); if(!k) k=1; u32 p=k&SM; while(ht[p]&&ht[p]!=k) p=(p+1)&SM; if(ht[p]==k) continue;
      u32 ce=(G(m,0x6203)>>2)|((G(m,0x6205)>>3)<<6)|((G(m,0x6216)?1:0)<<11)|((G(m,0x6215)&1)<<12); if(cell[ce]>=K) continue; cell[ce]++; ht[p]=k; pick[nb]=j; lk[d][nb++]=(Lk){o->par,o->act}; }
    #pragma omp parallel for num_threads(NT)
    for(int i=0;i<nb;i++) A[i]=C[pick[i]];
    na=nb; }
  int x=0; for(int e=L;e>=1;e--){ ac[e]=lk[e][x].act; x=lk[e][x].par; } return L; }
static void freel(int L){ for(int e=0;e<=L;e++){ free(lk[e]); lk[e]=0; } }
typedef struct { M m; int pts,n,fail; } Ck;
static void st(M*m,int n,int pts,int w,long t){ printf("frame %d points %d timer %d D%d lives %d J %02x,%02x fires",n,pts,G(m,0x62B1),G(m,0x6380),G(m,0x6228),G(m,0x6203),G(m,0x6205)); for(int i=0;i<5;i++){ int b=0x6400+32*i; if(G(m,b)&1) printf(" %02x,%02x/%x%s",G(m,b+3),G(m,b+0xF),G(m,b+0xD),G(m,b+0x19)==2?"F":""); } printf(" W%d %ld s\n",w,t); }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); int NF=atoi(v[3]),W0=atoi(v[4]); NT=atoi(v[5]); u64 seed=atoi(v[6]); FLOOR=atoi(v[7]); if(getenv("WD")) WD=atoi(getenv("WD")); if(getenv("FB")) FB=atoi(getenv("FB")); if(getenv("ZB")) ZB=atoi(getenv("ZB")); if(getenv("SB")) SB=atoi(getenv("SB")); if(getenv("SW")) SW=atoi(getenv("SW"));
  int WX=W0*8,L=getenv("SL")?atoi(getenv("SL")):200,LA=getenv("LA")?atoi(getenv("LA")):60; A=malloc(WX*sizeof(Nd)); C=malloc((long)WX*NA*sizeof(Nd)); sk=malloc(WX*NA*8L); ht=malloc(8L<<20); pick=malloc(WX*4L); ac=malloc(L+2); lk=calloc(L+2,sizeof*lk);
  static M r; Mv mv={0}; int tot=0; dk_reset(&r,0x80);
  if(v[1][0]=='-'&&!v[1][1]) mv_start(&r,&mv,getenv("COIN")?atoi(getenv("COIN")):600,0,0);
  else { FILE*f=fopen(v[1],"rb"); u8 b[2]; int last=0; if(!f) return 2; while(fread(b,1,2,f)==2){ mv_fr(&r,&mv,b[0],b[1]); int s=bcd(&r); static int on; if(!on){ if(G(&r,0x6005)==3&&G(&r,0x600A)==0x0C) on=1; last=s; } else if(s!=last){ tot+=(s-last+1000000)%1000000; last=s; } } fclose(f); }
  int f0=mv.n,nc=1; Ck*ck=malloc(20000*sizeof(Ck)); ck[0]=(Ck){r,tot,mv.n,0}; time_t t0=time(0); st(&r,mv.n,tot,W0,0); npk=0;
  while(ck[nc-1].n<f0+NF){ Ck*k=&ck[nc-1]; int W=W0<<(k->fail<3?k->fail:3); seed++; int g=seg(&k->m,k->pts,W,L,seed); freel(L); if(g<L){ printf("  beam died at frame %d (width %d, from %d)\n",k->n+g*STEP,W,k->n); if(++k->fail>2&&nc>1){ nc--; ck[nc-1].fail++; mv.n=ck[nc-1].n; } continue; }
    static M m; m=k->m; int last=bcd(&m),pts=k->pts; for(int e=1;e<=L-LA;e++) for(int f=0;f<STEP;f++){ mv_fr(&m,&mv,ACT[ac[e]][f],0); int s=bcd(&m); pts+=(s-last+1000000)%1000000; last=s; } ck[nc]=(Ck){m,pts,mv.n,0}; nc++; mv_save(&mv,v[2]); st(&m,mv.n,pts,W,time(0)-t0); } }
