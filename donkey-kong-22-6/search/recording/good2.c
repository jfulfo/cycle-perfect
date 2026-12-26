// Enemy-free states of the rivet screen from which a seventh rivet is still possible in time, with waiting allowed:
// d0 = earliest frame the state is reached, b = fewest further frames until Jumpman is in the flight that removes the seventh rivet;
// that flight has to start before the time-out kills Jumpman, so keeps d0+b <= LIM = 1106. work/good7s.dat = (u16 b, state)
// needs about 2.3 GB. usage: good2 LIM
#include <omp.h>
#include "dk.h"
#include "mk226.h"
#include "model.h"
#include "key.h"
static M base; static const int ins[8]={0,I_R,I_L,I_U,I_D,I_J,I_J|I_R,I_J|I_L};
#define HB 27
static u32*ht; static S*st; static u32 ns; static inline long fnd(const S*s,u64 k){ u64 i=k>>(64-HB); while(ht[i]){ if(!memcmp(&st[ht[i]-1],s,sizeof(S))) return ht[i]-1; i=(i+1)&((1u<<HB)-1); } return -1-(long)i; }
int main(int c,char**v){ setbuf(stdout,0); int LIM=atoi(v[1]); rom_load(); mk_start(&base,22,5,0,0,0x80); for(int r=2;r<32;r++) for(int k=0;k<32;k++) TILE0[r][k]=base.vid[(31-k)*32+r];
  u32 cap=60000000; st=malloc(cap*sizeof(S)); ht=calloc(1u<<HB,4); u16*b=malloc(cap*2); static u32 off[2000]; S s=START; canon(&s); st[0]=s; ns=1; ht[key(&s)>>(64-HB)]=1; off[0]=0; int d; int first7=0; long w7=0;
  for(d=0;;d++){ off[d+1]=ns; u32 e=ns; for(u32 i=off[d];i<e;i++){ if(__builtin_popcount(st[i].mask)<=1) { if(!first7) first7=d; w7++; continue; } int k=(st[i].jmp||st[i].land)?1:8; for(int j=0;j<k;j++){ S q=st[i]; mstep(&q,ins[j]); if(!q.alive&&__builtin_popcount(q.mask)>1) continue; if(d+1>=1106&&!q.jmp&&__builtin_popcount(q.mask)>1) continue; canon(&q); u64 h=key(&q); long f=fnd(&q,h); if(f<0){ if(ns==cap){ puts("too many"); return 1;} st[ns]=q; ht[-1-f]=++ns; } } } if(ns==e) break; }
  printf("states %u, last layer %d, earliest seventh rivet at frame %d (%ld states)\n",ns,d,first7,w7);
  #pragma omp parallel for num_threads(6)
  for(u32 i=0;i<ns;i++) { S q=st[i]; while(q.jmp&&q.alive&&__builtin_popcount(q.mask)>1) mstep(&q,0); b[i]=__builtin_popcount(q.mask)<=1?0:60000; }
  for(int it=0;it<40;it++){ long ch=0; for(int l=d;l>=0;l--){
      #pragma omp parallel for num_threads(6) reduction(+:ch) schedule(static,4096)
      for(u32 i=off[l];i<off[l+1];i++){ if(!b[i]) continue; int k=(st[i].jmp||st[i].land)?1:8,m=b[i]; for(int j=0;j<k;j++){ S q=st[i]; mstep(&q,ins[j]); if(!q.alive&&__builtin_popcount(q.mask)>1) continue; canon(&q); long f=fnd(&q,key(&q)); if(f>=0&&b[f]+1<m) m=b[f]+1; } if(m<b[i]){ b[i]=m; ch++; } } } printf("sweep %d: %ld changed\n",it,ch); if(!ch) break; }
  FILE*o=fopen("work/good7s.dat","wb"); long n=0; int dep=0; long hs[8]={0}; for(u32 i=0;i<ns;i++){ while(i>=off[dep+1]) dep++; if(b[i]<60000&&dep+b[i]<=LIM){ fwrite(&b[i],2,1,o); fwrite(&st[i],sizeof(S),1,o); n++; int z=(dep+b[i]-b[0])/2; if(z<0)z=0; if(z>7) z=7; hs[z]++; } } fclose(o); printf("start needs %d frames; kept %ld states with d0+b <= %d; by slack/2:",b[0],n,LIM); for(int i=0;i<8;i++) printf(" %ld",hs[i]); puts(""); }
