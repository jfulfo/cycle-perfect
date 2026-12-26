// close pick  IN OUT THREADS SEED            : from the end of movie IN (difficulty 1, right after the question at frame counter 1) plays the 30 free frames up to frame counter 2 in many ways and saves
//                                              the end whose Jumpman part (everything but the two random bytes) is the most common one: a good target for closing a cycle
// close close IN FRAME TARGETMOVIE OUT THREADS SEED MINUTES : IN ends (or is cut) at FRAME, a multiple of 32 frames before the free stretch; grows a pool of different states without jumps, then for each of them
//                                              all ways through the last 30 frames (equal states dropped, at most CAP kept), and compares every end with the machine at the end of TARGETMOVIE.
// Left out of the comparison here: score cells and task pointers 60B0-60BA, the score row of the screen, R (never read), WZ, Q, the program's own frame/lag counters. bin/board makes the complete check afterwards.
#include "dk.h"
#include "movie.h"
#include <stddef.h>
#include <time.h>
#include <omp.h>
#define L 30
static inline u64 rd8(const void*p){ u64 x; memcpy(&x,p,8); return x; }
static inline u64 mx(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static int TM,CAP=3000,TX=-1; static const u8 INP[5]={0,1,2,4,8};
static int still(M*m,int b){ return (G(m,b)&1)&&G(m,b+0x19)==2&&G(m,b+0x0D)==0&&G(m,b+0x0E)==0x62&&G(m,b+0x0F)==0xF0; }
static int ok(M*m){ return G(m,0x600A)==0x0C&&G(m,0x6200)&&G(m,0x62B1)==TM&&still(m,0x6420)&&still(m,0x6460); }
static int air(M*m){ return G(m,0x6216)||G(m,0x621E); }
static int IGN=0; // env IGN=1: a test that leaves out 620B (the place of the last jump); such a meeting is not a cycle
static void clean(M*x,int rng){ if(IGN) G(x,0x620B)=0; for(int a=0x6B80;a<x->z.sp.w&&a<0x6C00;a++) G(x,a)=0; /* what lies below the stack pointer is left over from calls that are finished; the first lap may change it, later laps cannot (checked by check/real) */ for(int a=0x60B0;a<=0x60BA;a++) G(x,a)=0; for(int i=0;i<0x400;i++) if((i&31)==1) x->vid[i]=0; x->frame=0; x->lag=0;
#ifdef REALW
  x->ipc=x->vidn=0;
#endif
  x->z.r=0; x->z.wz.w=0; x->z.q=0; if(!rng) G(x,0x6018)=G(x,0x6019)=0; }
static u64 hs(const M*o,int rng){ M x=*o; clean(&x,rng); u64 h=1469598103934665603ull; const u8*p=(const u8*)&x; for(size_t i=0;i+8<=offsetof(M,lag);i+=8){ h=(h^rd8(p+i))*0x9E3779B97F4A7C15ull; h^=h>>29; } return h?h:1; }
#ifdef NSET // the other machines of the bundle: work RAM without score cells, video RAM is equal anyway; registers, clock and DMA chip have to come back too
static int alts(const M*a,const M*b){ for(int s=0;s<NSET-1;s++){ static __thread M x,y; *(M1*)&x=a->alt[s]; *(M1*)&y=b->alt[s]; clean(&x,1); clean(&y,1); if(memcmp(&x,&y,offsetof(M,lag))) return 0; } return 1; }
static long ALTF=0; // ends in which the first machine met the target but another one did not
#else
#define alts(a,b) 1
static long ALTF=0;
#endif
typedef struct { M m; u8 a[L]; } Nd;
// what 60 18 and 60 19 can still do. HI[left][d]: how often 6019 rose by d over the last `left` frames of the stretch, in random play; KS[left]: 6018 rises in the next frame by 6019 + KS (the same in all plays)
static int HI[L+1][256],ON[256]; static int KZ[L+1][256]; /* how often 6018 rose by 6019 + z in the frame; with the waits z is not always the same */ static u8 KS[L+1]; static int R0,R1,LI=-1; // LI: stick in the last frame of the target, prescribed for the ends too
static int can(M*m,int left){ int c=G(m,0x6019),s=G(m,0x6018); if(left==0) return s==R0&&c==R1; if(!HI[left][(R1-c)&255]) return 0; if(left==1) return KZ[1][(R0-s-c)&255]>0; if(left==2){ for(int z=0;z<256;z++) if(KZ[2][z]){ int s1=(s+c+z)&255; for(int y=0;y<256;y++) if(KZ[1][y]){ int c1=(R0-s1-y)&255; if(HI[1][(R1-c1)&255]&&ON[(c1-c)&255]) return 1; } } return 0; } return 1; }
// all ways through the stretch from A[0]: few states are carried at first, many at the end. *nd counts the different states two frames before the end before the test of the random bytes
static int tree(Nd*A,Nd*B,int cap,u64 q,Nd**E,long*emu,long*nd){ int na=1; static __thread u64*hs_; int HM=(1<<18)-1; if(!hs_) hs_=malloc(8L*(HM+1)); for(int t=0;t<L;t++){ int nb=0,left=L-t-1; int cp=left>=9?cap>>7:left>=2?cap>>(left-2):cap; if(cp<20) cp=20; memset(hs_,0,8L*(HM+1)); for(int i=0;i<na;i++) for(int j=0;j<5;j++){ if(!left&&LI>=0&&INP[j]!=LI) continue; Nd*o=&B[nb]; *o=A[i]; o->m.in0=INP[j]; o->m.in2=0; dk_first(&o->m); (*emu)++; o->a[t]=INP[j]; if(!ok(&o->m)||air(&o->m)) continue; int x=G(&o->m,0x6203); if(abs(x-TX)>left) continue;
        if(left!=2&&!can(&o->m,left)) continue; u64 h=hs(&o->m,1); int z=h&HM; while(hs_[z]&&hs_[z]!=h) z=(z+1)&HM; if(hs_[z]) continue; hs_[z]=h; if(left==2&&!can(&o->m,2)){ (*nd)++; continue; } if(!dk_rest(&o->m)) continue; if(left==2) (*nd)++; nb++; }
    if(!nb) return 0; if(nb>cp&&left){ for(int i=0;i<cp;i++){ q=mx(q+0x9e3779b97f4a7c15ull); int k=i+q%(nb-i); if(k!=i){ static __thread Nd tm; tm=B[i]; B[i]=B[k]; B[k]=tm; } } nb=cp; } Nd*s=A; A=B; B=s; na=nb; } *E=A; return na; }
static int load(M*r,Mv*mv,const char*fn,long cut){ dk_reset(r,0x80); FILE*f=fopen(fn,"rb"); u8 b[2]; if(!f) return 0; while((cut<0||mv->n<cut)&&fread(b,1,2,f)==2) mv_fr(r,mv,b[0],b[1]); fclose(f); return 1; }
static int walk(M*o,const M*a,u64 q,u8*rec){ *o=*a; for(int t=0;t<L;t++){ q=mx(q+0x9e3779b97f4a7c15ull); int x=G(o,0x6203),left=L-1-t,in=left<=0?0:abs(x-TX)>=left-1&&x!=TX?(x<TX?1:2):INP[q%5]; if(rec) rec[t]=in; o->in0=in; o->in2=0; dk_frame(o); if(!ok(o)) return 0; } return G(o,0x6203)==TX&&!air(o); }
// does some random play live on from here for 45 frames, through the question that comes at once? (with several settings: in all of them)
static int lives(const M*s,u64 q){ for(int j=0;j<600;j++){ M m=*s; int t; for(t=0;t<45;t++){ q=mx(q+0x9e3779b97f4a7c15ull); int x=G(&m,0x6203); m.in0=x<0x6B?1:x>0x75?2:INP[q%5]; m.in2=0; dk_frame(&m); if(!ok(&m)) break; } if(t==45) return 1; } return 0; }
typedef struct { u64 h; int n; } Cn; static int MIS[1<<14],BEST=9999,NEAR_=0; static int cc(const void*x,const void*y){ return ((Cn*)y)->n-((Cn*)x)->n; }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); if(getenv("IGN")) IGN=1; if(getenv("CAP")) CAP=atoi(getenv("CAP"));
  if(!strcmp(v[1],"pick")){ static M r; Mv mv={0}; if(!load(&r,&mv,v[2],-1)) return 2; TM=G(&r,0x62B1); printf("frame %d D%d counter %02x J %02x ok %d\n",mv.n,G(&r,0x6380),G(&r,0x601A),G(&r,0x6203),ok(&r)); if(!ok(&r)||(G(&r,0x601A)&31)) return 1; TX=getenv("TX")?strtol(getenv("TX"),0,16):0x70; int N=getenv("PN")?atoi(getenv("PN")):300000,NT=atoi(v[4]); u64 sd=atoi(v[5]); static Cn tb[1<<20]; long n=0; u64*hh=calloc(N,8),*qq=calloc(N,8);
    #pragma omp parallel for num_threads(NT) schedule(dynamic,64)
    for(int i=0;i<N;i++){ M m; qq[i]=mx(sd*1000003+i+1); if(walk(&m,&r,qq[i],0)) hh[i]=hs(&m,0); }
    for(int i=0;i<N;i++) if(hh[i]){ n++; int z=hh[i]&1048575; while(tb[z].h&&tb[z].h!=hh[i]) z=(z+1)&1048575; tb[z].h=hh[i]; tb[z].n++; } int k=0; for(int i=0;i<1<<20;i++) if(tb[i].h) tb[k++]=tb[i]; qsort(tb,k,sizeof(Cn),cc); double s=0; for(int i=0;i<k;i++) s+=(double)tb[i].n/n*tb[i].n/n;
    printf("%ld ends, %d different Jumpman parts, chance that two agree in it %.3g; shares of the most common ones:",n,k,s); for(int i=0;i<6&&i<k;i++) printf(" %.3g",(double)tb[i].n/n); puts("");
    int tried=0; for(int kd=0;kd<8&&kd<k;kd++) for(int i=0;i<N;i++) if(hh[i]==tb[kd].h){ static u8 a[L]; M m; walk(&m,&r,qq[i],a); tried++; if(!lives(&m,qq[i])) continue; printf("start number %d lives on, kind %d with share %.3g\n",tried,kd,(double)tb[kd].n/n); for(int t=0;t<L;t++) mv_add(&mv,a[t],0); mv_save(&mv,v[3]); printf("saved: frame %d counter %02x J %02x random %02x %02x\n",mv.n,G(&m,0x601A),G(&m,0x6203),G(&m,0x6018),G(&m,0x6019)); return 0; } printf("none of %d starts lives on\n",tried); return 1;  }
  static M r,tg; Mv mv={0},mt={0}; long cut=atol(v[3]); if(!load(&r,&mv,v[2],cut)||!load(&tg,&mt,v[4],-1)) return 2; int NT=atoi(v[6]); u64 seed=atoi(v[7]); double lim=atof(v[8])*60; TM=G(&r,0x62B1); u64 H=hs(&tg,1),HJ=hs(&tg,0); TX=G(&tg,0x6203); int r0=G(&tg,0x6018),r1=G(&tg,0x6019);
  printf("from frame %d (counter %02x, D%d, J %02x, ok %d) against the end of %s, frame %d (counter %02x, D%d, J %02x, random %02x %02x)\n",mv.n,G(&r,0x601A),G(&r,0x6380),G(&r,0x6203),ok(&r),v[4],mt.n,G(&tg,0x601A),G(&tg,0x6380),TX,r0,r1); if(!ok(&r)||(G(&r,0x601A)&31)) return 1;
  // pool: 32 frames at a time, without jumps, until there are enough different states. PRE = number of such steps
  int PRE=getenv("PRE")?atoi(getenv("PRE")):3,PC_=getenv("POOL")?atoi(getenv("POOL")):20000; typedef struct { M m; int par; u8 a[32]; } Pn; Pn**P=malloc((PRE+1)*sizeof(Pn*)); int*pn=calloc(PRE+1,sizeof(int)); for(int i=0;i<=PRE;i++) P[i]=malloc((i?(i<PRE?2048:PC_):1)*sizeof(Pn)); P[0][0].m=r; pn[0]=1;
  for(int s=1;s<=PRE;s++){ int cap=s<PRE?2048:PC_,nn=0,cv[256]={0},pv=s<PRE?8:PC_/100+1; long lim2=s<PRE?60000:PC_*(getenv("TR")?atol(getenv("TR")):40L); u64*seen=calloc(1<<18,8); // at most pv states with the same 6019, so that the pool spreads over all its values
    #pragma omp parallel num_threads(NT)
    { Pn o; u64 q=mx(seed*7919+s*104729+omp_get_thread_num()); long tr=0; for(;;){ int z; 
        #pragma omp atomic read
        z=nn; if(z>=cap||++tr>lim2/NT) break; q=mx(q+0x9e3779b97f4a7c15ull); int i=q%pn[s-1]; o=P[s-1][i]; o.par=i; int g=1; for(int t=0;t<32&&g;t++){ q=mx(q+0x9e3779b97f4a7c15ull); int x=G(&o.m,0x6203),in=INP[(q>>7)%5]; if(x<0x6A) in=1; if(x>0x76) in=2; o.m.in0=in; o.m.in2=0; dk_frame(&o.m); o.a[t]=in; if(!ok(&o.m)||air(&o.m)) g=0; } if(!g) continue; u64 h=hs(&o.m,1);
        #pragma omp critical
        { int k=h&262143; while(seen[k]&&seen[k]!=h) k=(k+1)&262143; int cvn=G(&o.m,0x6019); if(!seen[k]&&nn<cap&&cv[cvn]<pv){ seen[k]=h; cv[cvn]++; P[s][nn++]=o; } } } }
    free(seen); pn[s]=nn; { int w=0; for(int i=0;i<256;i++) w+=cv[i]>0; if(s%4==0||s==PRE) printf("step %d: %d different states, %d values of 6019\n",s,nn,w); } if(!nn) return 1; }
  // learn how 6019 moves over the stretch
  R0=r0; R1=r1; LI=mt.b[2*(mt.n-1)]; { u64 q=mx(seed+4242); int LN=getenv("LN")?atoi(getenv("LN")):200000; for(int k=0;k<LN;k++){ q=mx(q+0x9e3779b97f4a7c15ull); M m=P[PRE][q%pn[PRE]].m; u8 c[L+1],s[L+1]; int g=1; c[0]=G(&m,0x6019); s[0]=G(&m,0x6018); for(int t=0;t<L&&g;t++){ q=mx(q+0x9e3779b97f4a7c15ull); m.in0=INP[q%5]; m.in2=0; dk_frame(&m); if(!ok(&m)) g=0; c[t+1]=G(&m,0x6019); s[t+1]=G(&m,0x6018); } if(!g) continue; for(int t=0;t<L;t++){ HI[L-t][(u8)(c[L]-c[t])]++; u8 z=s[t+1]-s[t]-c[t]; if(k&&KS[L-t]!=z&&t>0) { static int w; if(!w++) printf("6018 does not follow the rule at frame %d\n",t); } KS[L-t]=z; KZ[L-t][z]++; } ON[(u8)(c[L-1]-c[L-2])]++; } int w=0,w1=0; for(int d=0;d<256;d++){ w+=HI[L][d]>0; w1+=HI[1][d]>0; } printf("6019 can rise by %d different amounts over the stretch, by %d in the last frame\n",w,w1); printf("ways of 6018 in the last two frames:"); for(int l=2;l>=1;l--){ for(int z=0;z<256;z++) if(KZ[l][z]) printf(" %d:%02x x%d",l,z,KZ[l][z]); } puts(""); }
  if(getenv("SHOW")){ int h[256]={0}; for(int i=0;i<pn[PRE];i++) h[G(&P[PRE][i].m,0x6019)]++; printf("pool 6019:"); for(int i=0;i<256;i++) if(h[i]) printf(" %02x x%d",i,h[i]); printf("\nrise over the stretch:"); for(int i=0;i<256;i++) if(HI[L][i]) printf(" %02x x%d",i,HI[L][i]); printf("\nneeded at the start of the stretch:"); for(int i=0;i<256;i++) if(HI[L][(R1-i)&255]>=6) printf(" %02x",i); puts(""); }
  int np=0; for(int i=0;i<pn[PRE];i++) if(HI[L][(R1-G(&P[PRE][i].m,0x6019))&255]>=6) np++; printf("%d of %d pool states can reach the target's 6019\n",np,pn[PRE]);
  { M y,z=tg; clean(&z,0); static int eq[1<<14]; int n=0; u64 q=seed; for(int k=0;k<3000;k++){ q=mx(q+0x9e3779b97f4a7c15ull); if(!walk(&y,&P[PRE][q%pn[PRE]].m,q,0)) continue; n++; clean(&y,0); u8*p=(u8*)&y,*w=(u8*)&z; for(size_t a=0;a<offsetof(M,lag);a++) if(p[a]!=w[a]) eq[a]++; } size_t br=(u8*)&G(&y,0x6000)-(u8*)&y,bv=(u8*)&y.vid[0]-(u8*)&y,bs=(u8*)&y.spr[0]-(u8*)&y; int cnt=0; printf("cells that differ from the target in all of %d random ends:",n); for(size_t a=0;a<offsetof(M,lag);a++) if(eq[a]==n){ cnt++; if(cnt<60) printf(a>=br&&a<br+0xC00?" %04zx":a>=bv&&a<bv+0x400?" vid%03zx":a>=bs&&a<bs+0x400?" spr%03zx":" other%zu",a>=br&&a<br+0xC00?0x6000+a-br:a>=bv&&a<bv+0x400?a-bv:a>=bs&&a<bs+0x400?a-bs:a); } printf(" (%d)\n",cnt); }
  long ends=0,nds=0,emu=0,tre=0,cj=0; int done=0,hit=0; double t0=omp_get_wtime(),lp=t0;
  #pragma omp parallel num_threads(NT)
  { Nd*A=malloc(CAP*5L*sizeof(Nd)),*B=malloc(CAP*5L*sizeof(Nd)),*E; for(;;){ int i;
      #pragma omp atomic capture
      i=done++; if(i>=pn[PRE]*20||hit||omp_get_wtime()-t0>lim) break; int ro=i/pn[PRE]; i%=pn[PRE]; if(HI[L][(R1-G(&P[PRE][i].m,0x6019))&255]<6) continue; A[0].m=P[PRE][i].m; long em=0,nd=0; int n=tree(A,B,CAP,mx(seed*31+i+ro*1000003L),&E,&em,&nd); int hh=-1,j=0; for(int k=0;k<n;k++) if(hs(&E[k].m,0)==HJ){ j++; if(hs(&E[k].m,1)==H&&!alts(&E[k].m,&tg)) ALTF++; else hh=k; }
      #pragma omp critical
      { { static M y,z; static int zi; if(!zi){ zi=1; z=tg; clean(&z,1); } for(int k=0;k<n;k++){ y=E[k].m; clean(&y,1); u8*p=(u8*)&y,*w=(u8*)&z; int d=0; for(size_t a=0;a<offsetof(M,lag);a++) if(p[a]!=w[a]){ MIS[a]++; d++; } if(d<BEST) BEST=d; if(d<=6&&NEAR_<40){ NEAR_++; printf("near:"); for(size_t a=0;a<offsetof(M,lag);a++) if(p[a]!=w[a]) printf(" %s%zx=%02x/%02x",a>=(size_t)((u8*)&G(&y,0x6000)-p)&&a<(size_t)((u8*)&G(&y,0x6000)-p)+0xC00?"":"o",a>=(size_t)((u8*)&G(&y,0x6000)-p)&&a<(size_t)((u8*)&G(&y,0x6000)-p)+0xC00?0x6000+a-((u8*)&G(&y,0x6000)-p):a,p[a],w[a]); puts(""); } } } ends+=n; cj+=j; nds+=nd; emu+=em; tre++; if(hh>=0&&!hit&&hs(&E[hh].m,1)==H){ hit=1; printf("MEETING after %ld trees, %ld states two frames before the end, %.0f s\n",tre,nds,omp_get_wtime()-t0); static int ch[1000]; int x=i; for(int s=PRE;s>=1;s--){ ch[s]=x; x=P[s][x].par; } for(int s=1;s<=PRE;s++) for(int t=0;t<32;t++) mv_add(&mv,P[s][ch[s]].a[t],0); for(int t=0;t<L;t++) mv_add(&mv,E[hh].a[t],0); mv_save(&mv,v[5]); printf("saved: frame %d, lap %d frames\n",mv.n,mv.n-mt.n); }
        if(omp_get_wtime()-lp>15){ lp=omp_get_wtime(); printf("%.0f s: %ld trees, %ld different states two frames before the end, %ld ends with both random bytes right, %ld frames of play\n",lp-t0,tre,nds,ends,emu); } } } }
  { M y; size_t br=(u8*)&G(&y,0x6000)-(u8*)&y,bv=(u8*)&y.vid[0]-(u8*)&y,bs=(u8*)&y.spr[0]-(u8*)&y; printf("fewest wrong cells %d; how often each cell is wrong in the ends with both random bytes right (%%):",BEST); for(size_t a=0;a<offsetof(M,lag)&&ends;a++) if(MIS[a]*50L>ends) printf(a>=br&&a<br+0xC00?" %04zx:%ld":a>=bv&&a<bv+0x400?" vid%03zx:%ld":a>=bs&&a<bs+0x400?" spr%03zx:%ld":" other%zu:%ld",a>=br&&a<br+0xC00?0x6000+a-br:a>=bv&&a<bv+0x400?a-bv:a>=bs&&a<bs+0x400?a-bs:a,MIS[a]*100L/ends); puts(""); }
  printf("end: %ld trees, %ld states, %ld ends with both random bytes right, %ld of them with the Jumpman part right, %ld frames of play, %s\n",tre,nds,ends,cj,emu,hit?"MEETING":"no meeting"); if(ALTF) printf("%ld ends met in the first setting only\n",ALTF); return !hit; }
