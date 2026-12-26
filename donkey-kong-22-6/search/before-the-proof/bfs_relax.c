// Exhaustive breadth-first search of the enemy-free model. Depth = play frame number (first play frame = 1).
// usage: bfs [log2 table] [squares 0/1] [maxdepth]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "dk.h"
#undef RD
#include "mk226.h"
#include "model_relax.h"
static M base;
static u64*tab; static u64 tmask,ntab;
static inline u64 mix(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static inline u64 key(const S*s){ u64 a,b; u32 c=0; memcpy(&a,s,8); memcpy(&b,(u8*)s+8,8); memcpy(&c,(u8*)s+16,sizeof(S)-16>4?4:sizeof(S)-16); u16 d; memcpy(&d,(u8*)s+20,2); u64 h=mix(a+0x9E3779B97F4A7C15ull); h=mix(h^b)+0x9E3779B97F4A7C15ull; h=mix(h^c^((u64)d<<32)); return h?h:1; }
static int insert(u64 k){ u64 i=k&tmask; while(tab[i]){ if(tab[i]==k) return 0; i=(i+1)&tmask; } tab[i]=k; if(++ntab>tmask*0.93){ puts("TABLE FULL"); fflush(stdout); exit(3);} return 1; }
typedef struct { S s; u32 par; u8 in; } N; // parent index into the previous layer
int main(int c,char**v){ int lg=c>1?atoi(v[1]):27; use_squares=c>2?atoi(v[2]):1; int maxd=c>3?atoi(v[3]):4000; int T=c>4?atoi(v[4]):0; /* T: play frame on which 6386 becomes 3 is T-1; from frame T on, a frame that ends with 6216=0 kills */ static long hist[9]; int lastd=0; getenv_noholes=c>5?atoi(v[5]):0; rom_load(); mk_start(&base,22,5,0,0,0x80);
  for(int r=2;r<32;r++) for(int k=0;k<32;k++) TILE0[r][k]=base.vid[(31-k)*32+r];
  tab=calloc(1ull<<lg,8); tmask=(1ull<<lg)-1; u64 cap=1<<22; S*cur=malloc(cap*sizeof(S)),*nxt=malloc(cap*sizeof(S)); u64 nc=1,nn; S st=START; cur[0]=st; insert(key(&st));
  static const int ins[7]={I_R,I_L,I_U,I_D,I_J,I_J|I_R,I_J|I_L}; int best=8; static int first[256]; first[255]=0;
  int d_end=0; for(int d=1;d<=maxd&&nc;d++){ d_end=d; nn=0; int won=0;
    for(u64 i=0;i<nc;i++){ int k= (cur[i].jmp||cur[i].land)?1:7; for(int j=0;j<k;j++){ S s=cur[i]; int w=mstep(&s,k==1?0:ins[j]); 
        if(s.mask!=cur[i].mask){ if(!first[s.mask]) first[s.mask]=d; int p=__builtin_popcount(s.mask); if(p<best){ best=p; printf("depth %d: %d rivets removed (mask %02x) states %lu alive %d jmp %d\n",d,8-p,s.mask,ntab,s.alive,s.jmp); fflush(stdout);} }
        if(T&&d>=T&&!w&&s.mask!=cur[i].mask) {} if(w){ won++; continue; } if(!s.alive) continue; if(T&&d>=T&&!s.jmp) continue; canon(&s); if(insert(key(&s))){ if(nn==cap){ cap*=2; cur=realloc(cur,cap*sizeof(S)); nxt=realloc(nxt,cap*sizeof(S)); } nxt[nn++]=s; } } }
    if(won){ printf("ALL EIGHT at depth %d (%d ways), states %lu\n",d,won,ntab); break; }
    S*t=cur;cur=nxt;nxt=t; nc=nn; if(d%50==0){ printf("  d %d layer %lu total %lu\n",d,nc,ntab); fflush(stdout);} }
  printf("search ended after depth %d, table %lu states, live layer %lu\n",d_end,ntab,nc); puts("earliest frame per rivet mask:"); for(int m=0;m<255;m++) if(first[m]) printf("%02x:%d ",m,first[m]); puts(""); }
