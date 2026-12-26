// Exhaustive check that model.h equals the ROM on EVERY state reachable in the enemy-free game with the
// exact 22-6 timer.  Runs the same BFS as bfs.c; for each expanded state the main play routine (197A) is
// executed by the Z80 core for all 32 joystick/button combinations (grounded / ladder states) or for 2
// random combinations (airborne/landing states, where the code never reads the stick except for scoring).
// Variables dropped by canon() and unrelated RAM (animation, RNG, frame counter, Kong timers) are filled
// with random junk each time, so the check also shows they do not matter.
// usage: rombfs [log2 table] [time-out frame] [threads] [every] [squares 0/1]; squares 0: both hazard squares smashed from the start
#include <omp.h>
#include "dk.h"
#include "mk226.h"
#include "model.h"
static M base; static u64*tab; static u64 tmask,ntab;
static inline u64 mix(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static inline u64 key(const S*s){ u64 a,b; u32 c=0; u16 d; memcpy(&a,s,8); memcpy(&b,(u8*)s+8,8); memcpy(&c,(u8*)s+16,4); memcpy(&d,(u8*)s+20,2); u64 h=mix(a+0x9E3779B97F4A7C15ull); h=mix(h^b)+0x9E3779B97F4A7C15ull; h=mix(h^c^((u64)d<<32)); return h?h:1; }
static int insert(u64 k){ u64 i=k&tmask; while(tab[i]){ if(tab[i]==k) return 0; i=(i+1)&tmask; } tab[i]=k; if(++ntab>tmask*0.93){ puts("TABLE FULL"); exit(3);} return 1; }
static M mm[8]; static u64 rr[8];
static inline u32 rn(int t){ u64 x=rr[t]; x^=x<<13; x^=x>>7; x^=x<<17; rr[t]=x; return x>>16; }
#define G(a) (m->ram[(a)-0x6000])
static int romstep(int th,const S*p,int in,S*out){ M*m=&mm[th]; 
  // template RAM is restored for everything the routine can touch
  memcpy(m->ram+0x200,base.ram+0x200,0x700); memcpy(m->ram,base.ram,0x100); 
  for(int i=0;i<8;i++){ int b=(p->mask>>i)&1,off=(i&1?0x12B:0x2CB)+5*(i>>1); G(0x6292+i)=b; if(b){ m->vid[off]=base.vid[off]; m->vid[off-1]=base.vid[off-1]; m->vid[off+1]=base.vid[off+1]; } else m->vid[off]=m->vid[off-1]=m->vid[off+1]=0x10; }
  G(0x6290)=__builtin_popcount(p->mask); G(0x6291)=p->ind;
  u32 j=rn(th),k=rn(th),l=rn(th);
  G(0x6200)=1; G(0x6203)=p->x; G(0x6205)=p->y; G(0x6215)=p->onl; G(0x6222)=p->tog; G(0x620F)=p->mv; G(0x621E)=p->land; G(0x6220)=p->far; G(0x6216)=p->jmp;
  if(p->jmp){ G(0x6204)=p->xf;G(0x6206)=p->yf;G(0x6210)=p->dxh;G(0x6211)=p->dxl;G(0x6212)=p->vh;G(0x6213)=p->vl;G(0x6214)=p->t;G(0x621F)=p->apex;G(0x620E)=p->y0; }
  else { G(0x6204)=j;G(0x6206)=j>>8;G(0x6210)=j>>16;G(0x6211)=j>>24;G(0x6212)=k;G(0x6213)=k>>8;G(0x6214)=k>>16;G(0x620E)=k>>24;G(0x621F)=0; }
  if(p->onl){ G(0x621A)=0; G(0x621B)=p->lt; G(0x621C)=p->lb; } else { G(0x621A)=l; G(0x621B)=l>>8; G(0x621C)=l>>16; }
  G(0x620B)=l>>4; G(0x620C)=l>>12; G(0x6224)=l&1; { static const u8 an[4]={0,1,2,4}; G(0x6202)=an[(l>>1)&3]; } G(0x6207)=(l>>24)&0x8F;
  u32 q=rn(th); G(0x6018)=q; G(0x6019)=q>>8; G(0x601A)=q>>16; G(0x6390)=(q>>24)&0x7f; G(0x6391)=j&1; G(0x62B4)=2+(k&127); G(0x6380)=1+(l%5); G(0x63A0)=0; G(0x639A)=0;
  G(0x6680)=G(0x6690)=0; // hammers removed (see difftest2 for hammers)
  G(0x6340)=0; G(0x6225)=0; G(0x6386)=0;
  // stop deployment of fires: 6380 decides interval, avoid the deployment frame by odd frame counter
  G(0x601A)|=1;
  G(0x6010)=(in&15)|((in&16)?0x80:0); G(0x6011)=in; G(0x600A)=0x0C;
  Z80*z=&m->z; z->sp.w=0x6BF0; m->ram[0xBF0]=0xFF; m->ram[0xBF1]=0x4F; z->pc.w=0x197A; int g=0; while(z->pc.w!=0x4FFF){ z80_step(m); if(++g>200000) return -1; }
  S s; memset(&s,0,sizeof s); s.x=G(0x6203);s.xf=G(0x6204);s.y=G(0x6205);s.yf=G(0x6206);s.dxh=G(0x6210);s.dxl=G(0x6211);s.vh=G(0x6212);s.vl=G(0x6213);s.t=G(0x6214);s.jmp=G(0x6216);s.land=G(0x621E);s.apex=G(0x621F);s.far=G(0x6220);s.onl=G(0x6215);s.tog=G(0x6222);s.mv=G(0x620F);s.lt=G(0x621B);s.lb=G(0x621C);s.y0=G(0x620E);s.ind=G(0x6291); for(int i=0;i<8;i++) if(G(0x6292+i)) s.mask|=1<<i; s.alive=G(0x6200);
  // VRAM must agree with the rivet flags; count must agree with 6290
  if(G(0x6290)!=__builtin_popcount(s.mask)) return -2;
  for(int i=0;i<8;i++){ int off=(i&1?0x12B:0x2CB)+5*(i>>1); int b=(s.mask>>i)&1; if(b? (m->vid[off]!=base.vid[off]||m->vid[off-1]!=base.vid[off-1]):(m->vid[off]!=0x10||m->vid[off-1]!=0x10||m->vid[off+1]!=0x10)) return -3; }
  *out=s; return G(0x600A); }
int main(int c,char**v){ int lg=c>1?atoi(v[1]):27; int T=c>2?atoi(v[2]):1106; int nth=c>3?atoi(v[3]):3; int every=c>4?atoi(v[4]):1; rom_load(); mk_start(&base,22,5,0,0,0x80); if(c>5&&!atoi(v[5])){ use_squares=0; base.ram[0x4A0]=base.ram[0x4C0]=0; }
  for(int r=2;r<32;r++) for(int k=0;k<32;k++) TILE0[r][k]=base.vid[(31-k)*32+r];
  for(int i=0;i<8;i++){ mm[i]=base; rr[i]=0x1234567+i*0x9E3779B97F4A7C15ull; }
  tab=calloc(1ull<<lg,8); tmask=(1ull<<lg)-1; u64 cap=1<<22; S*cur=malloc(cap*sizeof(S)),*nxt=malloc(cap*sizeof(S)); u64 nc=1; cur[0]=START; { S s=START; canon(&s); cur[0]=s; insert(key(&s)); }
  static const int ins[7]={I_R,I_L,I_U,I_D,I_J,I_J|I_R,I_J|I_L}; u64 romruns=0,ground=0,air=0,bad=0,combo=0; int best=0,d,won=0;
  for(d=1;nc;d++){ u64 nn=0;
    #pragma omp parallel for num_threads(nth) schedule(dynamic,256) reduction(+:romruns,ground,air,bad,combo)
    for(u64 i=0;i<nc;i++){ if(every>1&&(i%every)) continue; int th=omp_get_thread_num(); S p=cur[i]; int air_=p.jmp||p.land; int n=air_?2:32; if(air_) air++; else ground++;
      S succ[8]; if(!air_){ succ[7]=p; mstep(&succ[7],0); canon(&succ[7]); for(int j=0;j<7;j++){ succ[j]=p; mstep(&succ[j],ins[j]); canon(&succ[j]); } }
      for(int q=0;q<n;q++){ int in=air_?(int)(rn(th)&31):q; S a=p,b; int w=mstep(&a,in); int r=romstep(th,&p,in,&b); romruns++;
        int ok; if(r<0) ok=0; else if(w) ok=(r==0x16)&&b.mask==0; else if(!a.alive) ok=(r==0x0D)&&!b.alive; else { canon(&a); canon(&b); ok=(r==0x0C)&&!memcmp(&a,&b,sizeof a); }
        if(!ok){ bad++; if(bad<5){
          #pragma omp critical
          { printf("BAD depth %d in %d r %d w %d\n p",d,in,r,w); for(int e=0;e<(int)sizeof p;e++) printf(" %02x",((u8*)&p)[e]); printf("\n m"); for(int e=0;e<(int)sizeof p;e++) printf(" %02x",((u8*)&a)[e]); printf("\n r"); for(int e=0;e<(int)sizeof p;e++) printf(" %02x",((u8*)&b)[e]); puts(""); fflush(stdout);} } }
        if(!air_){ S e=p; mstep(&e,in); canon(&e); int f=0; for(int j=0;j<8;j++) if(!memcmp(&e,&succ[j],sizeof e)) f=1; if(!f) combo++; } } }
    if(bad||combo){ printf("STOP bad %lu combo %lu\n",bad,combo); return 1; }
    for(u64 i=0;i<nc;i++){ int k=(cur[i].jmp||cur[i].land)?1:7; for(int j=0;j<k;j++){ S s=cur[i]; int w=mstep(&s,k==1?0:ins[j]); int r=8-__builtin_popcount(s.mask); if(r>best) best=r; if(w){won++;continue;} if(!s.alive) continue; if(d>=T&&!s.jmp) continue; canon(&s); if(insert(key(&s))){ if(nn==cap){ cap*=2; cur=realloc(cur,cap*sizeof(S)); nxt=realloc(nxt,cap*sizeof(S)); } nxt[nn++]=s; } } }
    S*t=cur;cur=nxt;nxt=t;nc=nn; if(d%50==0){ printf("depth %d states %lu ROM calls %lu best %d\n",d,ntab,romruns,best); fflush(stdout);} }
  printf("FINISHED: search empty after depth %d; %lu states; expanded ground %lu air %lu; ROM executions %lu; mismatches 0; input combos not covered by the 8 basic inputs 0; completions %d; most rivets %d\n",d-1,ntab,ground,air,romruns,won,best); }
