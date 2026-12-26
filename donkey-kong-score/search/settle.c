// settle IN OUT START WIDTH THREADS SEED LAYERS : from frame START of a movie, a search for the state in which the fires 2 and 4 (slots 1 and 3) both stand at x 62 on the bottom floor
// and Jumpman is on the bottom floor to the right of them. No barrel, no death. Inputs only. Layers of 32 frames that start right after the asking frames.
#ifndef FIXED // -DFIXED: the fixed-wait model (DMA wait always 8n+4 cycles, no sound processor)
#define WITH_SND
#endif
#include <omp.h>
#include <time.h>
#include "dk.h"
#include "movie.h"
#define PL 32
static inline u64 mx(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static int still(M*m,int b){ return (G(m,b)&1)&&((G(m,b+0x19)==2&&G(m,b+0x0D)==0)||G(m,b+0x1C)); }
static int SL,OT,TM; static u8 R0[32]; // the fire's cells at the start
typedef struct { M m; int h,par,pa,ph; u8 ref,p13; u8 a[PL]; u8 n; } Nd; typedef struct { int par; u8 a[PL]; } Lk; // pa = pause so far, ph = part of the trip
static int bad(M*m){ return G(m,0x600A)!=0x0C||!G(m,0x6200)||G(m,0x62B1)<TM; }
static int same(M*m,int why){ int k=0; for(int i=0;i<32;i++){ if(i==0x16||i==0x13||i==0x05||i==0x03) continue; if(G(m,SL+i)!=R0[i]){ k++; if(why) printf(" +%02x %02x/%02x",i,G(m,SL+i),R0[i]); } } return k; }
static int fv(M*m,int b){ int x=G(m,b+0xE),y=G(m,b+0xF),d=G(m,b+0xD),z=still(m,b),dx=abs(x-0x62); if(!(G(m,b)&1)) return -2000; if(dx==0&&y==0xF0&&z) return 1500; if(dx<3&&y==0xF0&&z) return 700; // standing beside the right spot: it has to leave once more
 
  if(dx<3&&d==4) return 1000+(y-0xCD)*4; if(dx<3&&y<0xF0&&y>0xC8&&z) return 1000-G(m,b+0x1C)/2; if(dx<3&&d==8) return 700+(0xF0-y)*3; if(y>0xE4) return z?100:500-dx; if(y>0xC0) return z?150:600-dx; return z?-100:300-dx-(0xC0-y); }
static int good(M*m){ int jx=G(m,0x6203); int gp=(G(m,0x6436)-G(m,0x6476)+86)%43; /* distance of the turn counters: close together both fires would choose their way in the same few frames; a trip shifts one of them by 7 */ return gp>=13&&gp<=30&&!(((G(m,0x60B4)>>4)*100000L+(G(m,0x60B4)&15)*10000+(G(m,0x60B3)>>4)*1000+(G(m,0x60B3)&15)*100+(G(m,0x60B2)>>4)*10)%300)&&fv(m,0x6420)==1500&&fv(m,0x6460)==1500&&G(m,0x6205)>=0xE8&&jx>=0x68&&jx<0x98&&!G(m,0x6216); }
static int val(Nd*o){ M*m=&o->m; int jx=G(m,0x6203),jy=G(m,0x6205); int a=fv(m,0x6420),b=fv(m,0x6460); int g=(G(m,0x6436)-G(m,0x6476)+86)%43; if(g>21) g=43-g; if(g>13) g=13; if(g<13&&a==1500&&b==1500) a-=1200; /* parked with the turn counters too close: one of them has to go up and down once more */ return 40*g+a+b+(a<b?a:b)/2+(jy>=0xE4?100:0)+(jx>=0x68&&jx<0x90?150:0); }
static inline int fr(Nd*o,int in){ M*m=&o->m; m->in0=in; m->in2=0; dk_frame(m); o->a[o->n++]=in; return !bad(m); }
static int lay(Nd*S,u64 q,Nd*res){ static const u8 DI[8]={1,2,0,1,2,0,4,8},GI[8]={0,1,2,4,8,0,1,2}; int it=DI[(q>>3)&7],spent=0,jp=(q>>9)%5<2?(int)((q>>17)%26):99,aw=1+((q>>25)&1); Nd o=S[0]; q=mx(q);
  while(o.n<PL){ q=mx(q+0x9e3779b97f4a7c15ull); int air=G(&o.m,0x6216)||G(&o.m,0x621E),in=air?aw:(q&3)?it:GI[(q>>4)&7]; if(!air&&o.n==jp) in=16|(it&3); if(++spent>300) return 0; if(fr(&o,in)){ S[o.n]=o; continue; }
    int k=o.n-1-(int)((q>>10)%7); if(k<0) k=0; while(k>0&&(G(&S[k].m,0x6216)||G(&S[k].m,0x621E))) k--; o=S[k]; if((q>>20)%3==0) it=DI[(q>>23)&7]; if((q>>30)%4==0) jp=99; }
  *res=o; return 1; }
static int cmpd(const void*x,const void*y){ u64 a,b; memcpy(&a,x,8); memcpy(&b,y,8); return a<b?1:a>b?-1:0; }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); int ST=atoi(v[3]),W=atoi(v[4]),NT=atoi(v[5]),LL=atoi(v[7]); u64 seed=atoi(v[6]); static M r; Mv mv={0}; dk_reset(&r,0x80); { FILE*f=fopen(v[1],"rb"); u8 b[2]; if(!f) return 2; while((mv.n<ST||(G(&r,0x601A)&31)||G(&r,0x6216))&&fread(b,1,2,f)==2) mv_fr(&r,&mv,b[0],b[1]); fclose(f); } TM=25;
  printf("start frame %d D%d J %02x usable %d values %d %d\n",mv.n,G(&r,0x6380),G(&r,0x6203),!bad(&r)&&!(G(&r,0x601A)&31),fv(&r,0x6420),fv(&r,0x6460)); if(bad(&r)) return 1;
  int MC=W*8; Nd*A=malloc((long)W*sizeof(Nd)),*C=malloc((long)(MC+NT)*sizeof(Nd)); Lk*lk=malloc((LL+1L)*W*sizeof(Lk)); u64*sk=malloc(MC*8L+99); memset(&A[0],0,sizeof(Nd)); A[0].m=r; int na=1,d,hit=-1; time_t t0=time(0);
  for(d=0;d<LL&&hit<0;d++){ int nx=0; long tr=(long)W*60;
    #pragma omp parallel num_threads(NT)
    { Nd*S=malloc((PL+2)*sizeof(Nd)),*res=malloc(sizeof(Nd));
      #pragma omp for schedule(dynamic,4)
      for(long j=0;j<tr;j++){ int fu;
        #pragma omp atomic read
        fu=nx; if(fu>=MC) continue; int i=j%na; S[0]=A[i]; S[0].n=0; if(!lay(S,mx(seed*1000003+d*65537ull+j*0x9e3779b97f4a7c15ull),res)) continue; res->par=i; res->h=val(res)*8+(int)(mx(j*77+d)%300); int z;
        #pragma omp atomic capture
        z=nx++; if(z<MC) C[z]=*res; }
      free(S); free(res); }
    if(nx>MC) nx=MC; if(!nx){ printf("stuck at layer %d\n",d); break; } for(int i=0;i<nx;i++) sk[i]=((u64)(u32)(C[i].h+(1<<30))<<32)|i; qsort(sk,nx,8,cmpd); static int pc[100000]; memset(pc,0,W*4); static int cell[65536]; memset(cell,0,sizeof cell); int nb=0;
    for(int z=0;z<nx&&nb<W;z++){ Nd*o=&C[sk[z]&0xffffffff]; if(pc[o->par]>=6&&na>8) continue; u32 ce=mx((G(&o->m,0x6423)>>1)|(G(&o->m,0x642F)>>2)<<8|(u64)(G(&o->m,0x6463)>>1)<<16|(u64)(G(&o->m,0x646F)>>2)<<24|(u64)(G(&o->m,0x6203)>>3)<<32|(u64)(G(&o->m,0x6205)>>4)<<40|(u64)((G(&o->m,0x6436)-G(&o->m,0x6476)+86)%43)<<48)&65535; if(cell[ce]>=12) continue; cell[ce]++; pc[o->par]++; Lk*l=&lk[(d+1)*W+nb]; l->par=o->par; memcpy(l->a,o->a,PL); A[nb++]=*o; } na=nb;
    if(d%8==7){ M*m=&A[0].m; printf("layer %d (%ld s) pool %d best %d: J %02x,%02x D%d fires 2: %02x,%02x still %d  4: %02x,%02x still %d\n",d,(long)(time(0)-t0),na,val(&A[0]),G(m,0x6203),G(m,0x6205),G(m,0x6380),G(m,0x6423),G(m,0x642F),still(m,0x6420),G(m,0x6463),G(m,0x646F),still(m,0x6460)); }
    for(int i=0;i<na;i++) if(good(&A[i].m)){ hit=i; break; } }
  int x=hit>=0?hit:0; static int ch[5000]; for(int e=d;e>=1;e--){ ch[e]=x; x=lk[e*W+x].par; } for(int e=1;e<=d;e++) for(int f=0;f<PL;f++) mv_add(&mv,lk[e*W+ch[e]].a[f],0); mv_save(&mv,v[2]); printf(hit>=0?"DONE: frame %d saved\n":"not done, best saved: frame %d\n",mv.n); return hit<0; }
