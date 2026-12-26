// Beam search whose step is one jump (some ground frames with free stick, then a jump): in the air the stick cannot change the timing, so only the
// ground frames steer the random bytes. Same emulator as MAME 0.289, inputs only, nothing poked.
// usage: hop IN OUT FRAMES WIDTH TRIES THREADS SEED FLOOR
#ifndef FIXED // -DFIXED: the fixed-wait model (DMA wait always 8n+4 cycles, no sound processor)
#define WITH_SND
#endif
#include <omp.h>
#include <time.h>
#include "dk.h"
#include "movie.h"
#define ML 100
static inline u64 mx(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static int bcd(M*m){ int a=0; for(int i=2;i>=0;i--){ int b=G(m,0x60B2+i); a=a*100+(b>>4)*10+(b&15); } return a; }
static int FLOOR,RHO=80,SB=600,WD=10,GM=16,UP=0,UD=0; // RHO, WD in tenths
static int still(M*m,int b){ return (G(m,b+0x19)==2&&G(m,b+0x0D)==0)||G(m,b+0x1C); }
static int pot(M*m){ int jx=G(m,0x6203),jy=G(m,0x6205),sum=0; for(int i=0;i<5;i++){ int b=0x6400+32*i; if(!(G(m,b)&1)) continue; if(G(m,b+0x18)==1){ sum-=100; continue; } int dx=abs(G(m,b+3)-jx),dy=abs(G(m,b+0xF)-jy); dy=dy>5?dy-5:0; int d=(dx>20?dx-20:0)+3*dy; if(d>150) d=150;
    if(still(m,b)) sum+=SB-SB*d/75+((dy==0&&dx>=8&&dx<=20)?SB/4:0); else if(UP&&i!=1&&i!=3){ int fy=G(m,b+0xF); if(fy<0x59) fy=0x40; sum+=UP*(0xF0-fy)-(dx<24&&dy==0?UD:0); } else sum-=d*WD/10; } return sum; }
typedef struct { M m; int pts,last,t,h,par; u8 n; u8 a[ML]; } Nd;
static int cmpd(const void*x,const void*y){ u64 a=*(u64*)x,b=*(u64*)y; return a<b?1:a>b?-1:0; }
typedef struct { int par; u8 n; u8 a[ML]; } Lk; typedef struct { M m; int pts,n,fail; } Ck_;
static int NT;
static long WHY[6][4],BYF[5][2]; // [difficulty][ok, barrel, death, other]; [fire][still or not]
static void why(Nd*o,int ok){ M*m=&o->m; int d=G(m,0x6380)%6; if(ok){
  #pragma omp atomic
  WHY[d][0]++; return; }
  int k=G(m,0x62B1)<FLOOR?1:(!G(m,0x6200)||G(m,0x600A)!=0x0C)?2:3;
  #pragma omp atomic
  WHY[d][k]++;
  if(k==2) for(int i=0;i<5;i++){ int b=0x6400+32*i; if((G(m,b)&1)&&abs(G(m,b+3)-G(m,0x6203))<8&&abs(G(m,b+5)-G(m,0x6205))<10){ int z=still(m,b);
  #pragma omp atomic
  BYF[i][z]++; } } }
static void whyp(void){ for(int d=1;d<6;d++) if(WHY[d][0]+WHY[d][1]+WHY[d][2]) printf("    D%d tries: fine %ld, barrel %ld, death %ld, other %ld\n",d,WHY[d][0],WHY[d][1],WHY[d][2],WHY[d][3]); printf("    touched by fire (moving/still):"); for(int i=0;i<5;i++) printf(" #%d %ld/%ld",i+1,BYF[i][0],BYF[i][1]); puts(""); memset(WHY,0,sizeof WHY); memset(BYF,0,sizeof BYF); }
static inline int fr(Nd*o,int in){ M*m=&o->m; m->in0=in; m->in2=0; dk_frame(m); o->a[o->n++]=in; if(G(m,0x600A)!=0x0C||!G(m,0x6200)||G(m,0x62B1)<FLOOR) return 0; int s=bcd(m); if(s!=o->last){ o->pts+=(s-o->last+1000000)%1000000; o->last=s; } return 1; }
static int HOLD=1,BUD=170;
static int nst(M*m){ int k=0; for(int i=1;i<5;i+=2){ int b=0x6400+32*i; if((G(m,b)&1)&&still(m,b)&&abs(G(m,b+0xF)-0xF0)<6) k|=1<<i; } return k; } // fires standing on the bottom floor
// one step: ground frames with free stick, then usually a jump. A frame that lets a barrel go, kills, or sets a standing fire moving is taken back
// and tried with other inputs, until BUD frames are spent.
static int hop(Nd*o,u64 r){ static const u8 GI[8]={0,1,2,4,8,0,1,2}; static __thread Nd*S; if(!S) S=malloc(64*sizeof(Nd)); u64 q=r; int hold=HOLD&&(r>>40)%8, g=(r&3)==0?mx(r)%GM:mx(r)%(GM/3+1), nj=((r>>8)%100)<12, st=(r>>16)%4, bias=(r>>20)%5, spent=0; o->n=0; int need=nst(&o->m); if(nj&&!g) g=1; S[0]=*o; int i=0;
#define OKH (!hold||(nst(&o->m)&need)==need)
  for(;;){ int bad=0; if(i<g){ q=mx(q+0x9e3779b97f4a7c15ull); int a=GI[q&7]; if(bias==1&&(q>>8)&1) a=1; if(bias==2&&(q>>8)&1) a=2; spent++; if(!fr(o,a)||!OKH) bad=1; else { S[++i]=*o; continue; } }
    else { if(nj) return 1; int d=st==0?1:st==1?2:0,w=(r>>24)&1?1:2; if((r>>32)%16==0) w=0; int k0=o->n; if(!fr(o,16|d)||!fr(o,w)||!G(&o->m,0x6216)||!OKH) bad=1; while(!bad&&(G(&o->m,0x6216)||G(&o->m,0x621E))){ if(o->n>=ML-2) return 0; if(!fr(o,w)||!OKH) bad=1; } spent+=o->n-k0; if(!bad) return 1; }
    if(spent>BUD) return 0; q=mx(q+0x9e3779b97f4a7c15ull); int back=1+(q>>5)%5; i=i>back?i-back:0; *o=S[i]; if(i>=g) g=i+1; if((q>>12)%3==0&&g<40) g+=1+(q>>14)%3; if((q>>20)%4==0) st=(q>>22)%4; } }

#define BK 6
#define NB 40
static Nd*bk[NB]; static int bn[NB],BC; static Lk*lk; static int nl,cl=1<<16;
static Nd*C; static u64*sk;
// one segment: time buckets of BK frames, best W of each bucket expanded with T tries. returns link index of the best end node, or -1
static int seg(const Ck_*k,int W,int T,int LEN,u64 seed,int*died){ int t0=k->n; for(int i=0;i<NB;i++) bn[i]=0; nl=0; int lastb=0; Nd*r=&bk[0][0]; r->m=k->m; r->pts=k->pts; r->last=bcd((M*)&k->m); r->t=t0; r->par=-1; r->n=0; r->h=0; bn[0]=1; int best=-1,bh=-(1<<30);
  for(int q=0;q*BK<LEN+130;q++){ Nd*F=bk[q%NB]; int n=bn[q%NB]; if(!n){ if(q>lastb){ *died=q*BK; return best; } continue; }
    for(int i=0;i<n;i++) sk[i]=((u64)(u32)(F[i].h+(1<<30))<<32)|i; qsort(sk,n,8,cmpd); int pick[512],np=0; static u64 sig[512]; static int pp[512]; int WW=q?W:1;
    for(int z=0;z<n&&np<WW;z++){ int i=sk[z]&0xffffffff; M*m=&F[i].m; u64 s=mx(G(m,0x6018)|G(m,0x6019)<<8|G(m,0x601A)<<16|(u64)G(m,0x6203)<<24|(u64)G(m,0x6403)<<32|(u64)G(m,0x6443)<<40); int bad=0,sp=0,sc=0; int ce=(G(m,0x6203)>>2)|(G(m,0x6205)>>4)<<6|(G(m,0x6403)>>3)<<10|(G(m,0x640F)>>4)<<15|(G(m,0x640D)&15)<<19; static int cc[512]; for(int y=0;y<np;y++){ if(sig[y]==s) bad=1; if(pp[y]==F[i].par) sp++; if(cc[y]==ce) sc++; } if(bad||sp>W/3+1||sc>W/8) continue; sig[np]=s; cc[np]=ce; pp[np]=F[i].par; pick[np++]=i; }
    int id[512]; for(int y=0;y<np;y++){ if(nl==cl){ cl*=2; lk=realloc(lk,cl*sizeof(Lk)); } Lk*l=&lk[nl]; l->par=F[pick[y]].par; l->n=F[pick[y]].n; memcpy(l->a,F[pick[y]].a,ML); id[y]=nl++; if(q*BK>=LEN&&F[pick[y]].h-0*q>bh){ bh=F[pick[y]].h; best=id[y]; } }
    if(q*BK>=LEN){ bn[q%NB]=0; if(best>=0&&q*BK>=LEN+60) return best; continue; }
    int N=np*(q?T:T*20);
    #pragma omp parallel num_threads(NT)
    { Nd*o=malloc(sizeof(Nd));
      #pragma omp for schedule(dynamic,8)
      for(int j=0;j<N;j++){ int y=j%np; *o=F[pick[y]]; o->par=id[y]; u64 r=mx(seed*1000003+q*65537ull+j*0x9e3779b97f4a7c15ull); { int ok=hop(o,mx(r)); why(o,ok); if(!ok) continue; } o->t+=o->n; o->h=o->pts*10+pot(&o->m)*10-RHO*((o->t-t0)%BK); int z=(o->t-t0)/BK; if(z<=q) z=q+1;
        #pragma omp critical
        { int w=z%NB; if(bn[w]<BC) bk[w][bn[w]++]=*o; else { int mi=mx(r)%BC; if(bk[w][mi].h<o->h) bk[w][mi]=*o; } if(z>lastb) lastb=z; } }
      free(o); }
    bn[q%NB]=0; }
  return best; }

static void st(M*m,int n,int pts,int w,long t,int f0,int p0){ printf("frame %d points %d (%.2f per frame) timer %d D%d lives %d J %02x,%02x fires",n,pts,n>f0?(double)(pts-p0)/(n-f0):0.,G(m,0x62B1),G(m,0x6380),G(m,0x6228),G(m,0x6203),G(m,0x6205)); for(int i=0;i<5;i++){ int b=0x6400+32*i; if(G(m,b)&1) printf(" %02x,%02x/%x%s",G(m,b+3),G(m,b+0xF),G(m,b+0xD),G(m,b+0x19)==2?"F":""); } printf(" W%d %ld s\n",w,t); }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); int NF=atoi(v[3]),W0=atoi(v[4]),T0=atoi(v[5]); NT=atoi(v[6]); u64 seed=atoi(v[7]); FLOOR=atoi(v[8]);
#define E(n) if(getenv(#n)) n=atoi(getenv(#n));
  E(RHO) E(SB) E(WD) E(GM) E(HOLD) E(BUD) E(UP) E(UD) int LEN=1500,LA=300; E(LEN) E(LA) long target=0; if(getenv("TARGET")) target=atol(getenv("TARGET"));
  BC=1500; for(int i=0;i<NB;i++) bk[i]=malloc(BC*sizeof(Nd)); sk=malloc(BC*8L); lk=malloc(cl*sizeof(Lk));
  static M r; Mv mv={0}; int tot=0; dk_reset(&r,0x80); { FILE*f=fopen(v[1],"rb"); u8 b[2]; int last=0,on=0; if(!f) return 2; while(fread(b,1,2,f)==2){ mv_fr(&r,&mv,b[0],b[1]); int s=bcd(&r); if(!on){ if(G(&r,0x6005)==3&&G(&r,0x600A)==0x0C) on=1; last=s; } else if(s!=last){ tot+=(s-last+1000000)%1000000; last=s; } } fclose(f); }
  // land first
  int last=bcd(&r); while(G(&r,0x6216)||G(&r,0x621E)){ mv_fr(&r,&mv,1,0); int s=bcd(&r); tot+=(s-last+1000000)%1000000; last=s; }
  int f0=mv.n,p0=tot,nc=1,cc=4096; Ck_*ck=malloc(cc*sizeof(Ck_)); ck[0]=(Ck_){r,tot,mv.n,0}; time_t t0=time(0); st(&r,mv.n,tot,W0,0,f0,p0); npk=0;
  while(ck[nc-1].n<f0+NF&&(!target||ck[nc-1].pts<target)){ Ck_*k=&ck[nc-1]; int W=W0<<(k->fail<2?k->fail:2),T=T0<<(k->fail<3?k->fail:3); if(W>500) W=500; seed++; int died=0; int e=seg(k,W,T,LEN,seed,&died);
    if(e<0){ printf("  search ran empty %d frames after frame %d (width %d)\n",died,k->n,W); st(&k->m,k->n,k->pts,W,time(0)-t0,f0,p0); whyp(); if(++k->fail>2&&nc>1){ nc--; ck[nc-1].fail++; mv.n=ck[nc-1].n; } continue; }
    static int ch[4000]; int nh=0; for(int x=e;x>0;x=lk[x].par) ch[nh++]=x; static M m; m=k->m; int la=bcd(&m),pts=k->pts,n0=mv.n; for(int i=nh-1;i>=0&&mv.n<n0+LEN-LA;i--){ Lk*l=&lk[ch[i]]; for(int f=0;f<l->n;f++){ mv_fr(&m,&mv,l->a[f],0); int s=bcd(&m); pts+=(s-la+1000000)%1000000; la=s; } }
    if(nc==cc){ cc*=2; ck=realloc(ck,cc*sizeof(Ck_)); } ck[nc]=(Ck_){m,pts,mv.n,0}; nc++; mv_save(&mv,v[2]); st(&m,mv.n,pts,W,time(0)-t0,f0,p0); if(getenv("V")) whyp(); else memset(WHY,0,sizeof WHY),memset(BYF,0,sizeof BYF); } if(getenv("V")) puts("done"); }
