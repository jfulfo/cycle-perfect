// hop IN CUT OUT THREADS SEED : cuts the movie at frame CUT (frame counter a multiple of 32), then one sideways jump to the left that wins no points, and back beside the standing fires.
// Why: walking and straight jumps never change the class (x + (620F==1)) & 1 of Jumpman; a jump to the left from the lower ground moves Jumpman 21 pixels and changes it.
// Steps of 32 frames, each from just after one question about a barrel to just after the next: walk right, jump at the first frame of a step, walk back. In every step random plays from a pool of states. Inputs only.
#include <omp.h>
#include "dk.h"
#include "movie.h"
#define NP 4000
#define MS 24
static inline u64 mx(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static int still(M*m,int b){ return (G(m,b)&1)&&G(m,b+0x19)==2&&G(m,b+0x0D)==0&&G(m,b+0x0E)==0x62&&G(m,b+0x0F)==0xF0; }
static int TM; static int ok(M*m){ return G(m,0x600A)==0x0C&&G(m,0x6200)&&G(m,0x62B1)>=TM&&still(m,0x6420)&&still(m,0x6460); }
static int air(M*m){ return G(m,0x6216)||G(m,0x621E); }
static int cls(M*m){ return (G(m,0x6203)+(G(m,0x620F)==1))&1; }
static int low(M*m){ return G(m,0x6205)==0xF0&&G(m,0x6203)>=0x7D; } // take-off from the lower ground: 21 pixels (from x 80 on Jumpman stands one pixel higher and flies 21.5)
typedef struct { M m; int par; u8 a[32]; } Nd; // phase: 0 walk right, 1 the 64 frames of the jump, 2 back
int main(int c,char**v){ setbuf(stdout,0); rom_load(); static M r; Mv mv={0}; long cut=atol(v[2]); dk_reset(&r,0x80); FILE*f=fopen(v[1],"rb"); u8 b[2]; while(mv.n<cut&&fread(b,1,2,f)==2) mv_fr(&r,&mv,b[0],b[1]); fclose(f); TM=G(&r,0x62B1); if(mv.n!=cut||!ok(&r)||air(&r)||(G(&r,0x601A)&31)){ puts("cut not usable"); return 1; }
  int k0=cls(&r),NT=atoi(v[4]); u8 s0[3]; for(int i=0;i<3;i++) s0[i]=G(&r,0x60B2+i); u64 sd=atoi(v[5]); Nd*P[MS+1]; int n[MS+1]; for(int i=0;i<=MS;i++) P[i]=malloc(NP*sizeof(Nd)); P[0][0].m=r; n[0]=1; int ph=0;
  for(int s=1;s<=MS;s++){ int nn=0,far=0; if(ph==0){ for(int i=0;i<n[s-1];i++) far+=low(&P[s-1][i].m); if(far>=200) ph=1; } else if(ph<3) ph++; // 1: take-off, 2: landing, 3: back
    double t0=omp_get_wtime(); long tr=0;
    #pragma omp parallel num_threads(NT) reduction(+:tr)
    { static __thread Nd o; u64 q=mx(sd*7919+s*104729+omp_get_thread_num()); static const u8 IN[5]={0,1,2,4,8},AI[3]={0,4,8}; while(nn<NP&&omp_get_wtime()-t0<20){ q=mx(q+0x9e3779b97f4a7c15ull); int i=q%n[s-1]; o=P[s-1][i]; o.par=i; int x=G(&o.m,0x6203); if(ph==1&&!low(&o.m)) continue; tr++; int g=1; for(int t=0;t<32&&g;t++){ q=mx(q+0x9e3779b97f4a7c15ull); int u=(q>>40)%8,z=(q>>20)%5; x=G(&o.m,0x6203); int in; if(air(&o.m)) in=AI[(q>>20)%3]; else if(ph==1&&t==0) in=0x12; else if(ph==0) in=x>=0x7F?2:u<5?1:IN[z]; else in=x>0x74?(u<5?2:IN[z]):x<0x6B?1:IN[z];
            o.m.in0=in; o.m.in2=0; dk_frame(&o.m); o.a[t]=in; if(!ok(&o.m)) g=0; for(int k=0;k<3;k++) if(G(&o.m,0x60B2+k)!=s0[k]) g=0; } if(!g) continue; if(ph!=1&&air(&o.m)) continue;
          #pragma omp critical
          if(nn<NP) P[s][nn++]=o; } }
    n[s]=nn; int hit=-1,lo=255,hi=0; for(int i=0;i<nn;i++){ int x=G(&P[s][i].m,0x6203); if(x<lo) lo=x; if(x>hi) hi=x; if(ph>=2&&x>=0x6A&&x<=0x76&&cls(&P[s][i].m)!=k0) hit=i; } printf("step %d phase %d: %d states from %ld plays, x %02x..%02x\n",s,ph,nn,tr,lo,hi); if(!nn) return 1;
    if(hit>=0){ int ch[MS+1]; for(int e=s;e>=1;e--){ ch[e]=hit; hit=P[e][hit].par; } for(int e=1;e<=s;e++) for(int t=0;t<32;t++) mv_fr(&r,&mv,P[e][ch[e]].a[t],0); printf("saved: frame %d, class %d -> %d, x %02x, ok %d\n",mv.n,k0,cls(&r),G(&r,0x6203),ok(&r)); mv_save(&mv,v[3]); return 0; } }
  puts("not found"); return 1; }
