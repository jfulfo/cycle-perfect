// smash IN OUT START WIDTH THREADS SEED LAYERS : from frame START of a movie with fires 2 and 4 standing on the bottom floor and the timer at 25: fetch the lower hammer (right side, second floor),
// smash the roaming fires 1 and 3, come back beside the standing pair. No barrel may go, fires 2 and 4 must keep standing. Inputs only. Layers of 32 frames that start right after the asking frames.
#ifndef FIXED // -DFIXED: the fixed-wait model (DMA wait always 8n+4 cycles, no sound processor)
#define WITH_SND
#endif
#include <omp.h>
#include <time.h>
#include "dk.h"
#include "movie.h"
#define PL 32
static inline u64 mx(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static int bcd(M*m){ int a=0; for(int i=2;i>=0;i--){ int b=G(m,0x60B2+i); a=a*100+(b>>4)*10+(b&15); } return a; }
static int still(M*m,int b){ return (G(m,b)&1)&&((G(m,b+0x19)==2&&G(m,b+0x0D)==0)||G(m,b+0x1C)); }
static int NOHAM=0,r0n; // env NOHAM: no hammer before this frame
static int JQ=8; // at most 1/JQ of the pool with Jumpman in the same place
static int BG=260; // frames that one layer may spend on tries (env BG)
static int FREE=0; // env FREE=1: fires 2 and 4 may walk, but both have to live and must not become twins (same place and same turn counter: twins see the same random byte and stay together for ever)
static int bad(M*m){ if(G(m,0x600A)!=0x0C||!G(m,0x6200)||G(m,0x62B1)<25) return 1; if(FREE) return !(G(m,0x6420)&1)||!(G(m,0x6460)&1)||(G(m,0x6436)==G(m,0x6476)&&G(m,0x642E)==G(m,0x646E)&&G(m,0x642F)==G(m,0x646F)); return !still(m,0x6420)||!still(m,0x6460); }
static int alive(M*m){ return (G(m,0x6400)&1)+(G(m,0x6440)&1); }
static int floor_(int x,int y){ static const int T[6]={0xF0,0xD0,0xAF,0x8E,0x6D,0x4D}; int b=0; for(int i=1;i<6;i++) if(abs(y-T[i])<abs(y-T[b])) b=i; return b+1; }
static int val(M*m){ int k=alive(m),jx=G(m,0x6203),jy=G(m,0x6205),h=G(m,0x6217)||G(m,0x6218),jf=floor_(jx,(G(m,0x6216)||G(m,0x621E))?G(m,0x620C):jy),s=(2-k)*3000; 
  if(k&&!h){ int d= jf==1? abs(jx-0xCB)+(jx<0xCF&&jx>0xC7?(0xEB-jy):24)+24 : jf==2? abs(jx-0xBB):200; s+=600-d; for(int i=0;i<3;i+=2){ int b=0x6400+32*i; if(G(m,b)&1){ int f=floor_(G(m,b+3),G(m,b+0xF)); s-=30*abs(f-2); } } return s; }
  if(k){ int best=0,sum=0; for(int i=0;i<3;i+=2){ int b=0x6400+32*i; if(!(G(m,b)&1)) continue; int f=floor_(G(m,b+3),G(m,b+0xF)),v=400-90*abs(f-jf)-(f==jf?abs(G(m,b+3)-jx):60); if(v>best) best=v; sum+=v; } return s+900+best+sum/4; }
  return s+1000+(jf==1?400-abs(jx-0x74):jf==2?250-abs(jx-0xCB)+(jx<0xCF&&jx>0xC7?(jy-0xD3)*2:0):0); }
typedef struct { M m; int pts,last,h,par; u8 a[PL]; u8 n; } Nd; typedef struct { int par; u8 a[PL]; } Lk;
static inline int fr(Nd*o,int in){ M*m=&o->m; m->in0=in; m->in2=0; dk_frame(m); o->a[o->n++]=in; int s=bcd(m); if(s!=o->last){ o->pts+=(s-o->last+1000000)%1000000; o->last=s; } return !bad(m); }
static int lay(Nd*S,u64 q,Nd*res){ static const u8 DI[8]={1,2,4,8,0,1,2,4},GI[8]={0,1,2,4,8,0,1,2}; int it=DI[(q>>3)&7],spent=0,jp=(q>>9)%5==0?(int)((q>>17)%24):99,aw=1+((q>>25)&1); Nd o=S[0]; q=mx(q);
  while(o.n<PL){ q=mx(q+0x9e3779b97f4a7c15ull); int air=G(&o.m,0x6216)||G(&o.m,0x621E),in=air?aw:(q&3)?it:GI[(q>>4)&7]; if(!air&&o.n==jp&&!G(&o.m,0x6217)) in=16|(it&3); if(++spent>BG) return 0; if(fr(&o,in)){ S[o.n]=o; continue; }
    int k=o.n-1-(int)((q>>10)%7); if(k<0) k=0; while(k>0&&(G(&S[k].m,0x6216)||G(&S[k].m,0x621E))) k--; o=S[k]; if((q>>20)%3==0) it=DI[(q>>23)&7]; if((q>>30)%4==0) jp=99; }
  *res=o; return 1; }
static int cmpd(const void*x,const void*y){ u64 a=*(u64*)x,b=*(u64*)y; return a<b?1:a>b?-1:0; }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); if(getenv("FREE")) FREE=1; if(getenv("NOHAM")) NOHAM=atoi(getenv("NOHAM")); if(getenv("JQ")) JQ=atoi(getenv("JQ")); if(getenv("BG")) BG=atoi(getenv("BG")); int ST=atoi(v[3]),W=atoi(v[4]),NT=atoi(v[5]),LL=atoi(v[7]); u64 seed=atoi(v[6]); static M r; Mv mv={0}; int tot=0; dk_reset(&r,0x80); { FILE*f=fopen(v[1],"rb"); u8 b[2]; int last=0,on=0; while(mv.n<ST&&fread(b,1,2,f)==2){ mv_fr(&r,&mv,b[0],b[1]); int s=bcd(&r); if(!on){ if(G(&r,0x6005)==3&&G(&r,0x600A)==0x0C) on=1; last=s; } else if(s!=last){ tot+=s-last; last=s; } }
    while(((G(&r,0x601A)&31)||G(&r,0x6216))&&fread(b,1,2,f)==2) mv_fr(&r,&mv,b[0],b[1]); fclose(f); tot=bcd(&r); }
  printf("start frame %d D%d J %02x,%02x timer %d usable %d, roaming fires %d\n",mv.n,G(&r,0x6380),G(&r,0x6203),G(&r,0x6205),G(&r,0x62B1),!bad(&r),alive(&r)); if(bad(&r)) return 1;
  // the layers must start right after the asking frames: if the movie ends earlier, go on with random stick movements until then
  { static const u8 GI[8]={0,1,2,4,8,0,1,2}; u64 q=mx(seed+99); static M t; static u8 a[99]; int ok=0,n=0; for(int k=0;k<200000&&!ok;k++){ t=r; n=0; ok=1; int it=GI[mx(k+seed*7)&7]; while((G(&t,0x601A)&31)||G(&t,0x6216)){ q=mx(q+1); a[n]=(q>>5)%3?it:GI[q&7]; t.in0=a[n++]; t.in2=0; dk_frame(&t); if(bad(&t)||n>90){ ok=0; break; } } } if(!ok){ puts("cannot align"); return 1; } for(int i=0;i<n;i++) mv_add(&mv,a[i],0); r=t; tot=bcd(&r); printf("aligned at frame %d\n",mv.n); }
  r0n=mv.n;  int MC=W*8; Nd*A=malloc((long)W*sizeof(Nd)),*C=malloc((long)(MC+NT)*sizeof(Nd)); Lk*lk=malloc((LL+1L)*W*sizeof(Lk)); u64*sk=malloc(MC*8L+99); A[0].m=r; A[0].pts=tot; A[0].last=bcd(&r); A[0].n=0; int na=1,d; time_t t0=time(0); int hit=-1;
  for(d=0;d<LL&&hit<0;d++){ int nx=0; long tr=(long)W*60; 
    #pragma omp parallel num_threads(NT)
    { Nd*S=malloc((PL+2)*sizeof(Nd)),*res=malloc(sizeof(Nd));
      #pragma omp for schedule(dynamic,4)
      for(long j=0;j<tr;j++){ int fu; 
        #pragma omp atomic read
        fu=nx; if(fu>=MC) continue; int i=j%na; S[0]=A[i]; S[0].n=0; if(!lay(S,mx(seed*1000003+d*65537ull+j*0x9e3779b97f4a7c15ull),res)) continue; if(r0n+(d+1)*PL<NOHAM&&(G(&res->m,0x6217)||G(&res->m,0x6218))) continue; res->par=i; res->h=val(&res->m)*8+(int)(mx(j*77+d)%200); int z;
        #pragma omp atomic capture
        z=nx++; if(z<MC) C[z]=*res; }
      free(S); free(res); }
    if(nx>MC) nx=MC; if(!nx){ printf("stuck at layer %d\n",d); break; } for(int i=0;i<nx;i++) sk[i]=((u64)(u32)(C[i].h+(1<<30))<<32)|i; qsort(sk,nx,8,cmpd); static int pc[100000]; memset(pc,0,W*4); static int cell[65536]; memset(cell,0,sizeof cell); static int jq[512]; memset(jq,0,sizeof jq); int nb=0; 
    for(int z=0;z<nx&&nb<W;z++){ Nd*o=&C[sk[z]&0xffffffff]; if(pc[o->par]>=6&&na>8) continue; u32 ce=mx((G(&o->m,0x6203)>>3)|(G(&o->m,0x6205)>>4)<<8|(G(&o->m,0x6403)>>4)<<16|(u64)(G(&o->m,0x6443)>>4)<<24|(u64)(G(&o->m,0x640F)>>4)<<32|(u64)(G(&o->m,0x644F)>>4)<<40|(u64)(G(&o->m,0x6217)?1+(G(&o->m,0x6394)>>5):0)<<48)&65535; if(cell[ce]>=8) continue; int jc=(G(&o->m,0x6203)>>4)|(G(&o->m,0x6205)>>4)<<4|(G(&o->m,0x6217)?256:0); if(jq[jc]>=W/JQ) continue; jq[jc]++; cell[ce]++; // not too many with the same place of Jumpman
      pc[o->par]++; Lk*l=&lk[(d+1)*W+nb]; l->par=o->par; memcpy(l->a,o->a,PL); A[nb++]=*o; } na=nb;
    M*m=&A[0].m; if(d%6==5||alive(m)==0) printf("layer %d (%ld s) pool %d best %d: J %02x,%02x hammer %d fires 1:%d %02x,%02x 3:%d %02x,%02x points %d\n",d,(long)(time(0)-t0),na,A[0].h/8,G(m,0x6203),G(m,0x6205),G(m,0x6217),G(m,0x6400)&1,G(m,0x6403),G(m,0x640F),G(m,0x6440)&1,G(m,0x6443),G(m,0x644F),A[0].pts);
    for(int i=0;i<na;i++){ m=&A[i].m; if(!alive(m)&&!G(m,0x6217)&&!G(m,0x6216)&&floor_(G(m,0x6203),G(m,0x6205))==1&&abs(G(m,0x6203)-0x72)<10){ hit=i; break; } } }
  int x=hit>=0?hit:0; static int ch[5000]; for(int e=d;e>=1;e--){ ch[e]=x; x=lk[e*W+x].par; } for(int e=1;e<=d;e++) for(int f=0;f<PL;f++) mv_add(&mv,lk[e*W+ch[e]].a[f],0); mv_save(&mv,v[2]); printf(hit>=0?"DONE: frame %d saved\n":"not done, best saved: frame %d\n",mv.n); return hit<0; }
