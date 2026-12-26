// beam IN OUT ENDFRAME K THREADS SEED : Jumpman beside the two standing fires (x 62, bottom floor), one frame at a time. Every thread carries K states; each frame every state on the ground tries
// all stick positions (and a jump straight up), equal states are dropped, K are kept. Every 64 frames the threads mix their states. No barrel, no death, both fires keep standing. Inputs only.
// KB (env, 300) states are kept in the ten frames before and during the questions about a barrel
// env: GAP = wanted frames per jump (64), PTS = stop jumping when exactly so many points were won since the start, QUIET = no jump in the last so many frames before ENDFRAME (128)
#ifndef FIXED // -DFIXED: the fixed-wait model (DMA wait always 8n+4 cycles, no sound processor)
#define WITH_SND
#endif
#include <omp.h>
#include <time.h>
#include "dk.h"
#include "movie.h"
#define SEG 64
static inline u64 mx(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static int bcd(M*m){ int a=0; for(int i=2;i>=0;i--){ int b=G(m,0x60B2+i); a=a*100+(b>>4)*10+(b&15); } return a; }
static int still(M*m,int b){ return (G(m,b)&1)&&G(m,b+0x19)==2&&G(m,b+0x0D)==0&&G(m,b+0x0E)==0x62&&G(m,b+0x0F)==0xF0; }
static int TM,GAP=64,QUIET=128,KB=100,KA=80; // KA: states in the air (they cannot be steered, so many are needed to get one over the questions)
static int VERB=0; // env VERB=1: report every dead end
static int LASTX=0; // env LASTX: the last jump (the one that completes PTS) has to start at this x, because the game keeps the place of the last jump in 620B
static int TO=0; // env TO: no take-off when the frame counter is within so many frames of the end of the questions
static int BOOST=3; // env BOOST: after a dead end the pools of the next try are up to so many times larger
static int MU=1;
#define ROOM ((KB+KA)*BOOST)
static long PTS=1L<<40,END,F0;
typedef struct { M m; long pts; int last,par; u8 a[SEG]; } Nd; typedef struct { int par; u8 a[SEG]; } Lk;
static int ok(M*m){ return G(m,0x600A)==0x0C&&G(m,0x6200)&&G(m,0x62B1)>=TM&&still(m,0x6420)&&still(m,0x6460); }
static int air(M*m){ return G(m,0x6216)||G(m,0x621E); }
typedef struct { u64 k; int v,i; } Ca; static int cv(const void*x,const void*y){ return ((const Ca*)y)->v-((const Ca*)x)->v; }
static u64 key(Nd*o){ M*m=&o->m; return mx(G(m,0x6018)|G(m,0x6019)<<8|(u64)G(m,0x6203)<<16|(u64)G(m,0x6207)<<24|(u64)air(m)<<32|(u64)G(m,0x6214)<<33|(u64)G(m,0x6202)<<41|(u64)G(m,0x620F)<<49)^mx(o->pts+77); }
// one thread: n states in A for SEG frames; returns how many are left
static int run(Nd*A,Nd*B,int n,int K0,long f,u64 q){ static const u8 IN[6]={0,1,2,4,8,16}; static __thread Ca*ca; static __thread u64*hs; if(!ca){ ca=malloc(ROOM*6*sizeof(Ca)); hs=calloc(8192,8); }
  for(int t=0;t<SEG&&f<END;t++,f++){ int nb=0,fc=G(&A[0].m,0x601A)&31,near=G(&A[0].m,0x6436)<=4||G(&A[0].m,0x6476)<=4,K=(near||(fc<=10&&fc>=1)?KB:K0)*MU,KAx=KA*MU; /* near: a standing fire is about to choose its way again, and it may leave */ memset(hs,0,8192*8); long cap=(f-F0)*300/GAP+600; int stop=f>=END-QUIET;
    for(int i=0;i<n;i++){ int up=air(&A[i].m),jx=G(&A[i].m,0x6203); for(int j=0;j<(up?1:6);j++){ if(j==5&&(stop||(fc>0&&fc<TO)||A[i].pts>=PTS||A[i].pts>=cap||(jx<0x62?jx<0x4E||jx>0x58:jx<0x6A||jx>0x76)||(LASTX&&A[i].pts+300>=PTS&&jx!=LASTX))) continue; if(!up&&(jx<0x62?(j==1&&jx>=0x59)||(j==2&&jx<=0x4C):(j==1&&jx>=0x77)||(j==2&&jx<=0x69))) continue; // left of the fires: only a jump over them to the right
       
        Nd*o=&B[nb]; *o=A[i]; int in=up?1:j==5&&jx<0x62?17:IN[j]; o->m.in0=in; o->m.in2=0; dk_first(&o->m); o->a[t]=in; // in the air the stick is held to the right: the game then looks for points in a wider range
        if(!ok(&o->m)) continue; int s=bcd(&o->m); if(s!=o->last){ o->pts+=(s-o->last+1000000)%1000000; o->last=s; if(o->pts>PTS) continue; }
        u64 h=key(o); int z=h&8191; while(hs[z]&&hs[z]!=h) z=(z+1)&8191; if(hs[z]) continue; hs[z]=h; q=mx(q+0x9e3779b97f4a7c15ull); int x=G(&o->m,0x6203); ca[nb].i=nb; ca[nb].v=o->pts*2+(air(&o->m)?300+20*G(&o->m,0x6214):0)+q%200-(x<0x62?0:x<0x6A?40*(0x6A-x):x>0x76?40*(x-0x76):0)+(x>=0x62?3000:0); nb++; } }
    if(!nb) return 0; qsort(ca,nb,sizeof(Ca),cv); int ng=0,na=0,k=0;
    for(int z=0;z<nb;z++){ Nd*o=&B[ca[z].i]; int up=air(&o->m); if(up?na>=KAx:ng>=K) continue; if(!dk_rest(&o->m)) continue; if(up) na++; else ng++; A[k++]=*o; } n=k; }
  return n; }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); END=atol(v[3]); int K=atoi(v[4]),NT=atoi(v[5]); u64 seed=atoi(v[6]);
#define E(n) if(getenv(#n)) n=atol(getenv(#n));
  E(VERB) E(BOOST) E(KB) E(KA) E(TO) E(LASTX) E(GAP) E(PTS) E(QUIET) static M r; Mv mv={0}; dk_reset(&r,0x80); { FILE*f=fopen(v[1],"rb"); u8 b[2]; if(!f) return 2; while(fread(b,1,2,f)==2) mv_fr(&r,&mv,b[0],b[1]); fclose(f); } TM=G(&r,0x62B1); F0=mv.n; if(!ok(&r)){ puts("start not usable"); return 1; }
  int P=ROOM*NT,NS=(END-F0+SEG-1)/SEG,RB=getenv("RB")?atoi(getenv("RB")):48; /* env RB: how many steps back are kept in memory */ 
  Nd**T=malloc(NT*sizeof(Nd*)),**U=malloc(NT*sizeof(Nd*)); for(int i=0;i<NT;i++){ T[i]=malloc(ROOM*sizeof(Nd)); U[i]=malloc(ROOM*6*sizeof(Nd)); } Nd**R=malloc(RB*sizeof(Nd*)); int*rn=calloc(NS+1,sizeof(int)); for(int i=0;i<RB;i++) R[i]=malloc(P*sizeof(Nd)); Lk*lk=malloc((long)(NS+1)*P*sizeof(Lk));
  R[0][0].m=r; R[0][0].pts=0; R[0][0].last=bcd(&r); rn[0]=1; time_t t0=time(0); int s=0,fail=0,top=0,stuck=0; int*tn=calloc(NT,sizeof(int));
  while(s<NS){ Nd*S=R[s%RB]; int n=rn[s]; seed++;
    #pragma omp parallel num_threads(NT)
    { int w=omp_get_thread_num(),k=0; for(int i=w%n;k<ROOM&&(k==0||i<n);i+=NT){ T[w][k]=S[i]; T[w][k].par=i; k++; } tn[w]=run(T[w],U[w],k,K,F0+(long)s*SEG,mx(seed*1000+w)); }
    Nd*D=R[(s+1)%RB]; int m=0; static u64 sk[1<<17]; memset(sk,0,sizeof sk); int mxn=0; for(int w=0;w<NT;w++) if(tn[w]>mxn) mxn=tn[w]; for(int i=0;i<mxn;i++) for(int w=0;w<NT;w++) if(i<tn[w]){ u64 h=key(&T[w][i]); int z=h&131071; while(sk[z]&&sk[z]!=h) z=(z+1)&131071; if(sk[z]) continue; sk[z]=h; D[m]=T[w][i]; Lk*l=&lk[(long)(s+1)*P+m]; l->par=D[m].par; memcpy(l->a,D[m].a,SEG); m++; }
    if(!m){ if(VERB) printf("  no state left between %ld and %ld (counter %02x), %d went in, %ld s\n",F0+(long)s*SEG,F0+(long)(s+1)*SEG,G(&S[0].m,0x601A),n,(long)(time(0)-t0)); stuck++; fail++; MU=1+fail; if(MU>BOOST) MU=BOOST; int b=fail*2; if(b>RB-2) b=RB-2; if(s-b<top-(RB-2)) b=s-(top-(RB-2)); if(b>s) b=s; if(fail>60){ printf("gave up at frame %ld\n",F0+(long)s*SEG); break; } s-=b; if(s<0) s=0; continue; }
    s++; rn[s]=m; if(s>top){ top=s; fail=fail>0?fail-1:0; MU=1+fail; if(MU>BOOST) MU=BOOST; } if(s%100==0||s==NS){ long bp=0; for(int i=0;i<m;i++) if(D[i].pts>bp) bp=D[i].pts; printf("frame %ld (%ld s) states %d points won %ld D%d stuck %d\n",F0+(long)s*SEG,(long)(time(0)-t0),m,bp,G(&D[0].m,0x6380),stuck); } }
  int x=-1; if(s==NS){ Nd*D=R[s%RB]; for(int i=0;i<rn[s];i++) if(!air(&D[i].m)&&(x<0||D[i].pts>D[x].pts)) x=i; } if(x<0){ puts("no end"); return 1; } long pw=R[s%RB][x].pts; int J=G(&R[s%RB][x].m,0x6203);
  int*ch=malloc((NS+1)*sizeof(int)); for(int e=NS;e>=1;e--){ ch[e]=x; x=lk[(long)e*P+x].par; } for(int e=1;e<=NS;e++) for(int f=0;f<SEG&&mv.n<END;f++) mv_add(&mv,lk[(long)e*P+ch[e]].a[f],0); mv_save(&mv,v[2]); printf("saved: frame %d, points won %ld, J %02x\n",mv.n,pw,J); return 0; }
