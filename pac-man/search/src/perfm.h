// Perfect play of one Pac-Man level by beam search in the exact movement model (model2.h, copied from the pacman project).
// A "perfect" level: all 244 dots, both fruits, and on levels with blue time all four ghosts on each of the four energizers, no death.
#include <omp.h>
#include <immintrin.h>
#include <malloc.h>
#include <time.h>
#include "model2.h"
typedef struct { G g; u32 h; int fr; short fcl; short st; u8 msk,nf,dir,rem,fck,eat; float sc,sc2; u64 key; } P;   // h history record, fr frames since the start, fcl frames the fruit has been out, msk energizers done, nf fruits eaten
typedef struct { u32 prev; u16 n; u8 d; } H; static H*hist; static u32 nh; static const u32 HMAX=60000000;
#define T2(g,l,h) ((g)->t[0x40+((h)-0x20)*32+(l)-0x20])
static const u8 JY[4]={J_R,J_D,J_L,J_U}; static int BLUE;
static u8 walk[64][64]; static u8 dist[1024][1024]; // tile distances (with tunnel)
static inline int ti(int l,int h){ return (l-0x20)<<5|(h-0x20); }
static void maps(G*g){ memset(walk,0,sizeof walk); for(int h=0x21;h<=0x3a;h++) for(int l=0x20;l<0x40;l++) walk[l][h]=(tl(g,l,h)&0xC0)!=0xC0; memset(dist,255,sizeof dist);
  for(int l=0x20;l<0x40;l++) for(int h=0x21;h<=0x3a;h++) if(walk[l][h]){ int s=ti(l,h),a=0,b=0; static int q[2048]; dist[s][s]=0; q[b++]=l<<8|h; while(a<b){ int x=q[a++],l1=x>>8,h1=x&255; for(int k=0;k<4;k++){ int l2=l1+VL[k],h2=h1+VH[k]; if(h2==0x20) h2=0x3a; else if(h2==0x3b) h2=0x21; if(l2<0x20||l2>0x3f||!walk[l2][h2]||dist[s][ti(l2,h2)]!=255) continue; dist[s][ti(l2,h2)]=dist[s][ti(l1,h1)]+1; q[b++]=l2<<8|h2; } } } }
static inline int clampt(int l,int h){ if(h<0x21) h=0x21; if(h>0x3a) h=0x3a; return ti(l,h); }
static inline u64 mx(u64 z){ z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31); }
static u64 gkey(G*g){ u64 k=g->d[0x39]|(u64)g->d[0x3a]<<8|(u64)g->d[0x30]<<16; for(int n=0;n<4;n++) k=mx(k)+(g->d[0x31+2*n]|(u64)g->d[0x32+2*n]<<8|(u64)g->d[0x28+n]<<16|(u64)g->d[0xa0+n]<<20); return mx(k); }
// S_skip: leave the second fruit; TGT: ghosts to eat at the k-th energizer; S_more: layers to go on after the first solution, collecting endings of other lengths
static float DF=8; static int S_skip=0,TGT[4]={4,4,4,4},S_more=0; static u32 ENDH[6000]; static int ENDF[6000],nend; static int S_nf=0,S_msk=0,S_fcl=0,NEEDG=4; static int STALE=1500; static float DW[1024],DWA=12; static int FARM=12,ICAP=60; static P BP; static int WB=0,RQ=4,FLIM=450; static int PAT=400,BESTR,NOPR=0; // extra weight of a dot (learnt from failures); layers without progress before giving up
static float PW[5]={10,3,0,0,0.5f}; static float WGH=1,PW2=1; static long filt; // weight of gathering the ghosts
static float score(P*p,u32 noise){ G*g=&p->g; int me=clampt(g->d[0x39],g->d[0x3a]); int rem=0,near=99,comp=0,far=0; float ws=0; 
  { const __m256i A=_mm256_set1_epi8(0x10),B=_mm256_set1_epi8(0x14); u32 pv=0; const u8*dm=dist[me]; int ed=0; for(int h=0x21;h<=0x3a;h++){ __m256i q=_mm256_loadu_si256((const __m256i*)&T2(g,0x20,h)); u32 r=_mm256_movemask_epi8(_mm256_cmpeq_epi8(q,A)); if(!BLUE) r|=_mm256_movemask_epi8(_mm256_cmpeq_epi8(q,B)); rem+=__builtin_popcount(r); ed+=__builtin_popcount(r&(r<<1))+__builtin_popcount(r&pv); pv=r; int c=h-0x20; while(r){ int l=__builtin_ctz(r); r&=r-1; int j=l<<5|c,d=dm[j]; if(d<near) near=d; if(d>far) far=d; ws+=DW[j]; } } comp=rem-ed; } // comp: dots minus neighbour pairs = pieces minus loops
  int en=0; for(int h=0x21;h<=0x3a;h+=0x19) { if(T2(g,0x24,h)==0x14) en++; if(T2(g,0x38,h)==0x14) en++; }
  p->rem=rem+(BLUE?en:0); if(rem==0) near=0; float s=ws+rem*8+comp*PW[0]+near*PW[1]+far*PW[2]+(noise%16)*PW[4]; if(PW[3]!=0) for(int n=0;n<4;n++) if(g->d[0xa0+n]==1&&!g->d[0xac+n]){ int d=dist[clampt(g->d[0x31+2*n],g->d[0x32+2*n])][me]; if(d<12) s+=PW[3]*(12-d); } if(g->d[0xd2]&&g->d[0xd4]&&!(S_skip&&(S_skip>1||g->e[0x0e]>=170))){ int d=dist[me][clampt(0x32,0x2e)]; s+=d*2.0f-90; if(p->fcl+d*DF+5>FLIM) s+=100000; } s-=p->nf*150;
  p->sc2=1e9; if(BLUE&&en){ for(int h=0x21;h<=0x3a;h+=0x19) for(int l=0x24;l<=0x38;l+=0x14) if(T2(g,l,h)==0x14){ int e=ti(l,h),mx_=0,sum=0; for(int n=0;n<4;n++){ int d; if(g->d[0xa0+n]!=1||g->d[0xac+n]) d=40; else { d=dist[clampt(g->d[0x31+2*n],g->d[0x32+2*n])][e]; if(d>40) d=40; } sum+=d; if(d>mx_) mx_=d; } float v=mx_*2+sum*0.5f+dist[me][e]*PW2; if(v<p->sc2) p->sc2=v; } p->sc2+=(noise>>8)%16*0.3f; }
  return s; }
// one step of n frames with direction d; 0 = drop
static inline int adv(P*p,int d,int n,int*en,int*half){ EV ev; *en=0; for(int i=0;i<n;i++){ if(gframe(&p->g,JY[d],&ev)) return 0; p->fr++; if(ev.dot) p->st=0; else p->st++; if(ev.fruit&&S_skip&&(S_skip>1||p->g.e[0x0e]>=170)) return 0; if(ev.fruit){ p->nf++; p->fcl=0; p->fck=1; } if(p->fck&&++p->fck>=140){ p->fck=0; p->g.d[0xd4]=0; } if(p->g.d[0xd2]&&p->g.d[0xd4]&&++p->fcl>FLIM){ if(!(S_skip&&(S_skip>1||p->g.e[0x0e]>=170))) return 0; if(p->fcl>608) p->g.d[0xd2]=p->g.d[0xd3]=p->g.d[0xd4]=0,p->fcl=0; } if(ev.eat) p->eat++; if(ev.en){ *en=i+1; return i+1; } if(p->g.e[0x0e]==0xf4) return i+1; } return n; }
static inline int opts(G*g,int*o){ int l=g->d[0x39],h=g->d[0x3a],n=0,cur=g->d[0x30]&3; if(h<0x21||h>0x3a){ o[n++]=2; o[n++]=0; if(1){ return n; } } for(int k=0;k<4;k++) if((tl(g,l+VL[k],h+VH[k])&0xC0)!=0xC0||k==cur) o[n++]=k; return n; }
typedef struct { G g; P p; short par; u8 dir,n; } Q; // inner search node
// after an energizer: eat all four; returns up to MR results with their input records
typedef struct { P p; int nr; struct { u8 d; u8 n; } r[400]; } R;
static long inner_n,inner_ok;
static int inner(P*s,R*out,int MR,int CAP){ typedef struct { P p; int par; u8 d,n; int v; } N; static __thread N*nd; static __thread int cap; int need=CAP*160; if(cap<need){ free(nd); nd=malloc(need*sizeof(N)); cap=need; } int a=0,b=1,nn=1,nr=0; nd[0].p=*s; nd[0].p.eat=0; nd[0].par=-1; int lay=0;
  while(a<b&&lay<158&&nr<MR){ lay++; int st=nn; for(int i=a;i<b&&nr<MR;i++){ int o[4],no=opts(&nd[i].p.g,o); if(nd[i].p.g.d[0xa4]||nd[i].p.g.frz){ no=1; o[0]=nd[i].p.g.d[0x30]&3; } for(int j=0;j<no&&nn<need;j++){ N*x=&nd[nn]; x->p=nd[i].p; int en; int k=adv(&x->p,o[j],4,&en,0); if(!k||en) continue; x->par=i; x->d=o[j]; x->n=k; if(x->p.eat>=NEEDG&&!x->p.g.d[0xa4]&&!x->p.g.frz){ if(x->p.g.e[0x0e]>=0xf4) continue; R*r=&out[nr]; r->p=x->p; r->nr=0; int t[400],c=0; for(int y=nn;y>0;y=nd[y].par) t[c++]=y; while(c) { y_: ; int y=t[--c]; r->r[r->nr].d=nd[y].d; r->r[r->nr++].n=nd[y].n; } nr++; nn++; if(nr>=MR) break; continue; }
        if(k<4) continue; if(!x->p.g.d[0xa6]&&x->p.eat<NEEDG) continue; int v=-1000*x->p.eat,me=clampt(x->p.g.d[0x39],x->p.g.d[0x3a]); int mn=99,sm=0; for(int n=0;n<4;n++) if(x->p.g.d[0xa7+n]&&!x->p.g.d[0xac+n]){ int q=dist[clampt(x->p.g.d[0x31+2*n],x->p.g.d[0x32+2*n])][me]; if(q<mn) mn=q; sm+=q; } x->v=v+mn*3+sm; if(sm>(int)((x->p.g.d[0xcb]|x->p.g.d[0xcc]<<8)*4/8)+60&&BLUE<=240) continue; nn++; } }
    int m=nn-st; if(m>CAP){ // keep the best CAP by v
      static __thread int hs[8192]; memset(hs,0,sizeof hs); int mnv=1<<30; for(int i=st;i<nn;i++) if(nd[i].v<mnv) mnv=nd[i].v; for(int i=st;i<nn;i++){ int q=nd[i].v-mnv; if(q>8191) q=8191; hs[q]++; } int c=0,lim=0; for(;lim<8192;lim++){ if(c+hs[lim]>CAP) break; c+=hs[lim]; } int w=st,ex=CAP-c; for(int i=st;i<nn;i++){ int q=nd[i].v-mnv; if(q<lim||(q==lim&&ex-->0)){ if(w!=i) nd[w]=nd[i]; w++; } } nn=w; }
    a=st; b=nn; }
  return nr; }
static int cmpk(const void*a,const void*b){ float x=*(float*)a,y=*(float*)b; return x<y?-1:x>y; }
typedef struct { float s; u32 i; } KS;
#define NB 4096
static P*bk[NB]; static int bn[NB],bc[NB];
static void badd(int t,P*p){ if(t>=NB) return; if(bn[t]==bc[t]){ bc[t]=bc[t]?bc[t]*2:256; bk[t]=realloc(bk[t],bc[t]*sizeof(P)); } bk[t][bn[t]++]=*p; }
static long nfr;
// search from g0; dirs/len of the solution in out (one direction per frame); returns frames or 0
static int psearch(G*g0,int W,u32 seed,int NT,u8*out,int verbose,int maxt){ BLUE=(g0->d[0xbd]|g0->d[0xbe]<<8); if(BLUE<=1) BLUE=0; { static int o; if(!o){ o=1; mallopt(M_MMAP_THRESHOLD,1<<30); mallopt(M_TRIM_THRESHOLD,2000000000); mallopt(M_TOP_PAD,64<<20); } } maps(g0); if(!hist) hist=malloc(HMAX*sizeof(H)); nh=1; nfr=0; inner_n=inner_ok=0; for(int i=0;i<NB;i++) bn[i]=0; P s; memset(&s,0,sizeof s); s.g=*g0; s.dir=2; s.nf=S_nf; s.msk=S_msk; s.fcl=S_fcl; if(g0->d[0xd4]&&!g0->d[0xd2]) s.fck=1; /* points of the last fruit still shown */ badd(0,&s); static u64*tab; if(!tab) tab=malloc(8<<20); int found=0; time_t t0=time(0); int bestp=1<<30,bestt=0; static float LF[1024]; memset(LF,0,sizeof LF); float lfn=0;
  static P*ch; static int chc; static R*rs[8*4]; nend=0; int ft=0; for(int t=0;t<maxt&&!(found&&t>ft+S_more);t++){ int n=bn[t]; if(!n){ int any=0; for(int q=t+1;q<t+400&&q<NB;q++) any|=bn[q]; if(!any){ if(verbose) printf("  empty at frame %d\n",4*t); break; } continue; }
    // select: per number of energizers done a quota, no two alike, a cap per tile
    P*b=bk[t];
    #pragma omp parallel for num_threads(NT) schedule(static,64)
    for(int i=0;i<n;i++){ b[i].sc=score(&b[i],(u32)mx(seed*7919ull+t*100003ull+i)); b[i].key=gkey(&b[i].g)*31+b[i].msk; }
    static KS*ks; static int kc; if(kc<n){ kc=n*2; ks=realloc(ks,kc*sizeof(KS)); } static int gn[5],gr[5][250]; memset(gn,0,sizeof gn); memset(gr,0,sizeof gr); for(int i=0;i<n;i++){ ks[i].s=b[i].sc; ks[i].i=i; } qsort(ks,n,sizeof(KS),cmpk); static P*sel; static int sc_; if(sc_<200000){ sc_=200000; sel=realloc(sel,sc_*sizeof(P)); } int ns=0; int cap=W/4+2; static u8 tile[5*250][1024]; memset(tile,0,sizeof tile); int tb=1; while(tb<4*n) tb*=2; if(tb>1<<20) tb=1<<20; memset(tab,0,tb*8L);
    for(int i=0;i<n;i++){ P*p=&b[ks[i].i]; if(p->sc>50000) break; int e=BLUE?__builtin_popcount(p->msk):0; int me=clampt(p->g.d[0x39],p->g.d[0x3a]); int rq=BLUE&&e<4?p->rem/RQ:p->rem,G_=e*250+rq; if(gr[e][rq]>=W||tile[G_][me]>=cap||p->st>STALE||ns>=199999) continue; u64 q=p->key&(tb-1); int c=0; while(tab[q]){ if(tab[q]==p->key&&++c>=2) break; q=(q+1)&(tb-1); } if(c>=2) continue; tab[q]=p->key; gn[e]++; gr[e][rq]++; tile[G_][me]++; sel[ns++]=*p; }
    if(BLUE&&WB){ int WC=WB; for(int i=0;i<n;i++) ks[i].s=b[ks[i].i].sc2; qsort(ks,n,sizeof(KS),cmpk); memset(gr,0,sizeof gr);
    for(int i=0;i<n;i++){ P*p=&b[ks[i].i]; if(p->sc>50000) continue; if(p->sc2>1e8) break; int e=BLUE?__builtin_popcount(p->msk):0; int me=clampt(p->g.d[0x39],p->g.d[0x3a]); int rq=BLUE&&e<4?p->rem/RQ:p->rem,G_=e*250+rq; if(gr[e][rq]>=WB||tile[G_][me]>=cap||p->st>STALE||ns>=199999) continue; u64 q=p->key&(tb-1); int c=0; while(tab[q]){ if(tab[q]==p->key&&++c>=2) break; q=(q+1)&(tb-1); } if(c>=2) continue; tab[q]=p->key; gn[e]++; gr[e][rq]++; tile[G_][me]++; sel[ns++]=*p; } }
    if(verbose&&t%100==0){ int r[5]={999,999,999,999,999}; for(int i=0;i<ns;i++){ int e=BLUE?__builtin_popcount(sel[i].msk):0; if(sel[i].rem<r[e]) r[e]=sel[i].rem; } printf("  frame %d: %d states, by energizers done %d %d %d %d %d, fewest dots left %d %d %d %d %d, energizer tries %ld ok %ld, %lds\n",4*t,ns,gn[0],gn[1],gn[2],gn[3],gn[4],r[0],r[1],r[2],r[3],r[4],inner_n,inner_ok,(long)(time(0)-t0)); }
    { int pr=1<<30,pi=0; for(int i=0;i<ns;i++){ int e=BLUE?__builtin_popcount(sel[i].msk):0; int q=sel[i].rem+(4-e)*(BLUE?60:0)-sel[i].nf; if(q<pr) pr=q,pi=i; } if(pr<bestp){ bestp=pr; bestt=t; memset(LF,0,sizeof LF); lfn=0; }
      if(pr<=bestp+2) for(int i=0;i<ns;i++){ int e=BLUE?__builtin_popcount(sel[i].msk):0; if(sel[i].rem+(4-e)*(BLUE?60:0)-sel[i].nf<=bestp+2){ lfn++; for(int h=0x21;h<=0x3a;h++) for(int l=0;l<32;l++){ u8 k=T2(&sel[i].g,0x20+l,h); if(k==0x10||(k==0x14&&!BLUE)) LF[l<<5|(h-0x20)]++; } } }
      if(pr==bestp&&bestt==t){ BP=sel[pi]; } BESTR=bestp; if(!found&&t-bestt>PAT){ if(verbose) printf("  no progress since frame %d (best %d)\n",4*bestt,bestp); break; } }
    free(bk[t]); bk[t]=0; bn[t]=bc[t]=0;
    if(chc<ns*4){ chc=ns*4+1024; ch=realloc(ch,chc*sizeof(P)); } static u8*okc; static int okn; if(okn<chc){ okn=chc; okc=realloc(okc,okn); } memset(okc,0,ns*4); long fsum=0,it=0,io=0;
    #pragma omp parallel for num_threads(NT) schedule(dynamic,32) reduction(+:fsum,it,io)
    for(int i=0;i<ns;i++){ int o[4],no=opts(&sel[i].g,o); for(int j=0;j<no;j++){ P*x=&ch[i*4+j]; *x=sel[i]; int en,k=adv(x,o[j],4,&en,0); fsum+=4; if(!k||x->eat) continue; x->dir=o[j];
        if(en){ int before=__builtin_popcount(sel[i].msk); if(BLUE){ static __thread R*r; if(!r) r=malloc(3*sizeof(R)); int tg=TGT[before],lim=BLUE/12+6<FARM?BLUE/12+6:FARM,ng=0; for(int z=0;z<4;z++) if(x->g.d[0xa0+z]==1&&!x->g.d[0xac+z]){ int d=dist[clampt(x->g.d[0x31+2*z],x->g.d[0x32+2*z])][clampt(x->g.d[0x39],x->g.d[0x3a])]; if(d<=lim) ng++; } if(ng<tg) continue; NEEDG=tg; it++; int q=inner(x,r,(BLUE<=240&&tg==4)?2:1,BLUE<=240?160:ICAP); fsum+=2000; if(!q) continue; io++;
              #pragma omp critical
              for(int z=0;z<q;z++){ P y=r[z].p; y.msk=sel[i].msk|(1<<before); hist[nh]=(H){sel[i].h,k,o[j]}; u32 h=nh++; for(int w=0;w<r[z].nr;w++){ hist[nh]=(H){h,r[z].r[w].n,r[z].r[w].d}; h=nh++; } int pad=(4-y.fr%4)%4; int e2; int kd=y.g.d[0x30]&3; if(pad){ int k2=adv(&y,kd,pad,&e2,0); if(k2!=pad||e2) continue; hist[nh]=(H){h,pad,kd}; h=nh++; } y.h=h; y.eat=0; badd(y.fr/4,&y); }
              continue; } else { if(k<4){ int e2; int k2=adv(x,o[j],4-k,&e2,0); if(k2!=4-k) continue; } } }
        if(x->g.e[0x0e]==0xf4){ if(x->nf==2-S_skip&&(!BLUE||x->msk==15)) okc[i*4+j]=2+k; continue; }
        okc[i*4+j]=1; } }
    nfr+=fsum; inner_n+=it; inner_ok+=io;
    for(int c=0;c<ns*4&&!(found&&!S_more);c++) if(okc[c]){ if(nh>HMAX-1000000){ printf("history full\n"); return found; } P*x=&ch[c]; int k=okc[c]>=2?okc[c]-2:4; hist[nh]=(H){sel[c/4].h,k,x->dir}; x->h=nh++; if(okc[c]>=2){ int tot=0; for(u32 h=x->h;h;h=hist[h].prev) tot+=hist[h].n; int dup=0; for(int q=nend-1;q>=0&&q>nend-200;q--) dup|=ENDF[q]==tot; if(!dup&&nend<6000){ ENDF[nend]=tot; ENDH[nend++]=x->h; } if(!found){ int p=tot; for(u32 h=x->h;h;h=hist[h].prev) for(int q=0;q<hist[h].n;q++) out[--p]=hist[h].d; found=tot; ft=t; } } else badd(t+1,x); } }
  for(int i=0;i<NB;i++) if(bk[i]){ free(bk[i]); bk[i]=0; bn[i]=bc[i]=0; }
  if(!found&&lfn>0) for(int i=0;i<1024;i++) DW[i]+=DWA*LF[i]/lfn;
  return found; }

static int endpath(int i,u8*out){ int p=ENDF[i]; for(u32 h=ENDH[i];h;h=hist[h].prev) for(int q=0;q<hist[h].n;q++) out[--p]=hist[h].d; return ENDF[i]; }
