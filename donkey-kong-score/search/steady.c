// Steady pattern: Jumpman beside fires that stand still on the bottom floor, one jump in every 64 frames (two windows of the frame counter).
// Layers are 64 frames long and start right after a window (frame counter & 1F = 0). Same emulator as MAME 0.289, inputs only, nothing poked.
// usage: steady IN OUT FRAMES WIDTH THREADS SEED FLOOR      env: XL,XR = allowed x of Jumpman at the end of a layer; HOLD=0 lets fires move
#ifndef FIXED // -DFIXED: the fixed-wait model (DMA wait always 8n+4 cycles, no sound processor)
#define WITH_SND
#endif
#include <omp.h>
#include <time.h>
#include "dk.h"
#include "movie.h"
#define PL 64
static inline u64 mx(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static int bcd(M*m){ int a=0; for(int i=2;i>=0;i--){ int b=G(m,0x60B2+i); a=a*100+(b>>4)*10+(b&15); } return a; }
static int LG=18,LD=52,NJ=0,FLOOR,XL=0,XR=255,HOLD=1,NT;
static int still(M*m,int b){ return (G(m,b)&1)&&((G(m,b+0x19)==2&&G(m,b+0x0D)==0)||G(m,b+0x1C)); }
static int PAIR=0; // env PAIR=1: fires 2 and 4 have to stand at x 62 wherever Jumpman is
static int nst(M*m){ int k=0; if(PAIR){ for(int i=1;i<5;i+=2) if(still(m,0x6400+32*i)&&G(m,0x640E +32*i)==0x62&&G(m,0x640F +32*i)==0xF0) k|=1<<i; return k; } for(int i=1;i<5;i+=2){ int b=0x6400+32*i; if(still(m,b)&&(G(m,0x6216)||abs(G(m,b+0xF)-G(m,0x6205))<7)&&abs(G(m,b+3)-G(m,0x6203))<28) k|=1<<i; } return k; }
static int pot(M*m){ int s=0,jx=G(m,0x6203); for(int i=0;i<5;i++){ int b=0x6400+32*i; if(!(G(m,b)&1)) continue; int fy=G(m,b+0xF),dx=abs(G(m,b+3)-jx),dy=abs(fy-G(m,0x6205)); dy=dy>5?dy-5:0; if(still(m,b)){ if(!dy) s+=dx<9?200-20*(9-dx):dx<=19?200:dx<60?200-4*(dx-19):0; } else if(fy<0x59) s+=100; else { s+=(0xF0-fy)/2; if(!dy&&dx<30) s-=60; } } return s; }
typedef struct { M m; int pts,last,h,par; u8 n,a[PL+4]; } Nd; typedef struct { int par; u32 ck; u8 a[PL]; } Lk;
#define CKS(m) (G(m,0x6018)|G(m,0x6019)<<8|G(m,0x601A)<<16|(u32)G(m,0x6203)<<24)
static long spentf,wins,cost,nok,ntry;
static inline int fr(Nd*o,int in){ M*m=&o->m; m->in0=in; m->in2=0; dk_frame(m); o->a[o->n++]=in; if(G(m,0x600A)!=0x0C||!G(m,0x6200)||G(m,0x62B1)<FLOOR) return 0; int s=bcd(m); if(s!=o->last){ o->pts+=(s-o->last+1000000)%1000000; o->last=s; } return 1; }
// one layer from S[0]: g ground frames, jump, ground frames up to PL, with step-back on failure. result in *S0+PL
static int lay(Nd*S,u64 q,int bud,Nd*res){ static const u8 GI[8]={0,1,2,4,8,0,1,2}; int need=HOLD?nst(&S[0].m):0,i=0,spent=0,land=-1,g=mx(q)%(LG+1),jd=(q>>30)%4; Nd o=S[0]; int nojump=(q>>50)%100<NJ; if(nojump) g=99;
#define BAD(x) (!(x)||(nst(&o.m)&need)!=need)
  for(;;){ if(o.n==PL){ *res=o; return 1; } int bad=0; q=mx(q+0x9e3779b97f4a7c15ull);
    if(o.n==g&&land<0){ int d=jd==0?1:jd==1?2:0,w=(q>>9)&1?1:2,n0=o.n; bad=BAD(fr(&o,16|d))||BAD(fr(&o,w))||!G(&o.m,0x6216); while(!bad&&(G(&o.m,0x6216)||G(&o.m,0x621E))){ if(o.n>=PL){ bad=1; break; } bad=BAD(fr(&o,w)); } spent+=o.n-n0; if(!bad&&o.n>LD) bad=1; if(!bad){ land=o.n; S[o.n]=o; continue; } }
    else { bad=BAD(fr(&o,GI[q&7])); spent++; if(!bad){ S[o.n]=o; continue; } }
    if(spent>bud) break; int at=o.n-1,back=1+(q>>5)%6,to; if(land>=0&&at>=land){ to=at-back<land?land:at-back; if((q>>40)%6==0&&at-land<3){ land=-1; to=g>back?g-back:0; g=to+(q>>44)%4; if(g>LG) g=LG; } } else { to=(nojump||at<g?at:g)-back; if(to<0) to=0; if(!nojump){ g=to+(q>>13)%(back+3); if(g>LG) g=LG; jd=(q>>30)%4; } }
    o=S[to]; }
  #pragma omp atomic
  spentf+=spent; return 0; }
static int cmpd(const void*x,const void*y){ u64 a=*(u64*)x,b=*(u64*)y; return a<b?1:a>b?-1:0; }
typedef struct { M m; int pts,n,fail; } Ck;
static void st(M*m,int n,int pts,long t,int f0,int p0,int w){ printf("frame %d points %d (%.2f per frame) timer %d D%d lives %d J %02x,%02x fires",n,pts,n>f0?(double)(pts-p0)/(n-f0):0.,G(m,0x62B1),G(m,0x6380),G(m,0x6228),G(m,0x6203),G(m,0x6205)); for(int i=0;i<5;i++){ int b=0x6400+32*i; if(G(m,b)&1) printf(" %02x,%02x/%x%s",G(m,b+3),G(m,b+0xF),G(m,b+0xD),G(m,b+0x19)==2?"F":""); } printf(" last layer %d good, %ld s, tries %ld good %ld\n",w,t,ntry,nok); }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); int NF=atoi(v[3]),W=atoi(v[4]); NT=atoi(v[5]); u64 seed=atoi(v[6]); FLOOR=atoi(v[7]); int LL=16,LA=5,BUD=1500; long target=0;
#define E(n) if(getenv(#n)) n=atoi(getenv(#n));
  E(PAIR) E(LG) E(LD) E(XL) E(XR) E(HOLD) E(LL) E(LA) E(BUD) if(getenv("TARGET")) target=atol(getenv("TARGET")); int MC=W*3; Nd*A=malloc(W*sizeof(Nd)),*C=malloc(MC*4L*sizeof(Nd)); Lk*lk=malloc((LL+1L)*W*sizeof(Lk)); u64*sk=malloc(MC*32L);
  static M r; Mv mv={0}; int tot=0; dk_reset(&r,0x80); { FILE*f=fopen(v[1],"rb"); u8 b[2]; int last=0,on=0; if(!f) return 2; while(fread(b,1,2,f)==2){ mv_fr(&r,&mv,b[0],b[1]); int s=bcd(&r); if(!on){ if(G(&r,0x6005)==3&&G(&r,0x600A)==0x0C) on=1; last=s; } else if(s!=last){ tot+=(s-last+1000000)%1000000; last=s; } } fclose(f); }
  int cc=1024,nc=1; Ck*ck=malloc(cc*sizeof(Ck)); npk=0; time_t t0=time(0);
  // align: to the ground and to the end of a window, letting no barrel go (random tries)
  { Nd o; int ok=0; for(u64 q=mx(seed),k=0;k<200000&&!ok;k++){ o.m=r; o.n=0; o.pts=tot; o.last=bcd(&r); int f=0; ok=1; while(f<60){ if((G(&o.m,0x601A)&31)==0&&!G(&o.m,0x6216)&&!G(&o.m,0x621E)) break; q=mx(q+0x9e3779b97f4a7c15ull); static const u8 GI[8]={0,1,2,4,8,0,1,2}; if(!fr(&o,GI[q&7])){ ok=0; break; } f++; } if(f>=60) ok=0; if(HOLD&&(nst(&o.m)&nst(&r))!=nst(&r)) ok=0; } if(!ok){ puts("cannot align"); return 1; } for(int i=0;i<o.n;i++) mv_add(&mv,o.a[i],0); r=o.m; tot=o.pts; }
  int f0=mv.n,p0=tot; ck[0]=(Ck){r,tot,mv.n,0}; st(&r,mv.n,tot,0,f0,p0,0);
  while(ck[nc-1].n<f0+NF&&(!target||ck[nc-1].pts<target)){ Ck*k=&ck[nc-1]; int na=1,d,bud=BUD<<(k->fail<4?k->fail:4),lg=0; seed++; A[0].m=k->m; A[0].pts=k->pts; A[0].last=bcd(&k->m); A[0].n=0; spentf=0;
    for(d=0;d<LL;d++){ int nx=0; int tries=W*40; NJ=k->fail>1?5:0;
      #pragma omp parallel num_threads(NT)
      { Nd*S=malloc((PL+2)*sizeof(Nd)),*res=malloc(sizeof(Nd));
        #pragma omp for schedule(dynamic,1)
        for(int j=0;j<tries;j++){ int full; 
          #pragma omp atomic read
          full=nx; if(full>=MC) continue; int i=j%na; S[0]=A[i]; S[0].n=0; int okl=lay(S,mx(seed*1000003+d*65537ull+j*0x9e3779b97f4a7c15ull),bud,res);
          #pragma omp atomic
          ntry++;
          if(!okl) continue;
          #pragma omp atomic
          nok++; if(G(&res->m,0x6203)<XL||G(&res->m,0x6203)>XR) continue; res->par=i; res->h=res->pts+pot(&res->m); int z;
          #pragma omp atomic capture
          z=nx++; C[z]=*res; }
        free(S); free(res); }
      if(nx>MC*4) nx=MC*4; if(!nx) break; lg=nx; for(int i=0;i<nx;i++) sk[i]=((u64)(u32)(C[i].h+(1<<30))<<32)|i; qsort(sk,nx,8,cmpd); int nb=0; for(int z=0;z<nx&&nb<W;z++){ Nd*o=&C[sk[z]&0xffffffff]; int dup=0; for(int y=0;y<nb;y++) if(G(&A[y].m,0x6018)==G(&o->m,0x6018)&&G(&A[y].m,0x6019)==G(&o->m,0x6019)&&G(&A[y].m,0x6203)==G(&o->m,0x6203)) dup=1; if(dup) continue; Lk*l=&lk[(d+1)*W+nb]; l->par=o->par; l->ck=CKS(&o->m); memcpy(l->a,o->a,PL); A[nb++]=*o; } na=nb; }
    if(d<LL){ printf("  tries %ld good %ld;",ntry,nok); printf("  stuck at layer %d (try %d) from frame %d\n",d,k->fail,k->n); if(++k->fail>4&&nc>1){ nc--; ck[nc-1].fail++; mv.n=ck[nc-1].n; } if(k->fail>12) return 1; continue; }
    static int ch[1000]; int x=0; for(int e=LL;e>=1;e--){ ch[e]=x; x=lk[e*W+x].par; } static M m; m=k->m; int la=bcd(&m),pts=k->pts; for(int e=1;e<=LL-LA;e++) for(int f=0;f<PL;f++){ mv_fr(&m,&mv,lk[e*W+ch[e]].a[f],0); int s=bcd(&m); pts+=(s-la+1000000)%1000000; la=s; if(f==PL-1&&CKS(&m)!=lk[e*W+ch[e]].ck){ printf("REPLAY DIFFERS at layer %d: %08x, search had %08x\n",e,CKS(&m),lk[e*W+ch[e]].ck); return 3; } }
    if(nc==cc){ cc*=2; ck=realloc(ck,cc*sizeof(Ck)); } ck[nc]=(Ck){m,pts,mv.n,0}; nc++; mv_save(&mv,v[2]); { static int part=0; int p=mv.n/36364; if(!part) part=p; if(p>part){ part=p; char t[300]; sprintf(t,"%s.%02d",v[2],p); mv_save(&mv,t); sprintf(t,"%s.%02d.state",v[2],p); FILE*g=fopen(t,"wb"); if(g){ fwrite(&m,sizeof m,1,g); fclose(g); } } } st(&m,mv.n,pts,time(0)-t0,f0,p0,lg); } puts("done"); }
