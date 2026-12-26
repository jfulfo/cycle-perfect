// Forward enemy-free BFS with the exact timer, layers written to disk, then a backward pass that keeps only
// states lying on a (layered) path that reaches >= GOAL rivets.  Output: work/good<GOAL>.dat = sorted (depth,key,state)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "dk.h"
#include "mk226.h"
#include "model.h"
#include "key.h"
static M base;
int main(int c,char**v){ int goal=c>1?atoi(v[1]):7; int T=1106; rom_load(); mk_start(&base,22,5,0,0,0x80); for(int r=2;r<32;r++) for(int k=0;k<32;k++) TILE0[r][k]=base.vid[(31-k)*32+r];
  hs_init(27); u64 cap=1<<22; S*cur=malloc(cap*sizeof(S)),*nxt=malloc(cap*sizeof(S)); u64 nc=1; { S s=START; canon(&s); cur[0]=s; hs_insert(key(&s)); }
  FILE*f=fopen("work/layers.dat","w+b"); static u64 off[4000]; static u64 cnt[4000]; u64 tot=0; int d;
  static const int ins[7]={I_R,I_L,I_U,I_D,I_J,I_J|I_R,I_J|I_L};
  for(d=0;nc;d++){ off[d]=tot; cnt[d]=nc; fwrite(cur,sizeof(S),nc,f); tot+=nc; u64 nn=0;
    for(u64 i=0;i<nc;i++){ int k=(cur[i].jmp||cur[i].land)?1:7; if(8-__builtin_popcount(cur[i].mask)>=goal) continue; for(int j=0;j<k;j++){ S s=cur[i]; int w=mstep(&s,k==1?0:ins[j]); if(w){ puts("eight?!"); return 1; } if(!s.alive) continue; if(d+1>=T&&!s.jmp) { if(8-__builtin_popcount(s.mask)<goal) continue; } canon(&s); if(hs_insert(key(&s))){ if(nn==cap){ cap*=2; cur=realloc(cur,cap*sizeof(S)); nxt=realloc(nxt,cap*sizeof(S)); } nxt[nn++]=s; } } }
    S*t=cur;cur=nxt;nxt=t;nc=nn; }
  printf("forward: %lu states, last layer %d\n",tot,d-1); fflush(stdout); int D=d-1; hs_free();
  FILE*g=fopen(goal==7?"work/good7.dat":"work/good6.dat","wb"); hs_init(22); u64 total=0; int first=-1;
  for(d=D;d>=0;d--){ if(cnt[d]>cap){ cap=cnt[d]; cur=realloc(cur,cap*sizeof(S)); } fseek(f,off[d]*sizeof(S),SEEK_SET); fread(cur,sizeof(S),cnt[d],f); static u64 newk[1<<21]; u64 ng=0;
    for(u64 i=0;i<cnt[d];i++){ S p=cur[i]; int ok=8-__builtin_popcount(p.mask)>=goal; if(!ok){ int k=(p.jmp||p.land)?1:7; for(int j=0;j<k&&!ok;j++){ S s=p; mstep(&s,k==1?0:ins[j]); if(!s.alive) continue; canon(&s); if(hs_has(key(&s))) ok=1; } }
      if(ok){ if(ng==1<<21){ puts("good overflow"); return 1; } newk[ng++]=key(&p); u32 dd=d; fwrite(&dd,4,1,g); fwrite(&p,sizeof p,1,g); } }
    hs_clear(); for(u64 i=0;i<ng;i++) hs_insert(newk[i]); total+=ng; if(ng&&first<0) first=d; if(d%100==0) printf("layer %d good %lu\n",d,ng); }
  printf("good states %lu, deepest %d\n",total,first); fclose(g); remove("work/layers.dat"); }
