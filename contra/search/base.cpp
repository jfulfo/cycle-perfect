// base contra.nes contra.starts file from [n] : for each frame f>=from: cycles left before the interrupt in frame f+1 without input, the smallest over all input pairs' sums, and in f+2..f+n without input
#include "common.hpp"
#include "nesfast.hpp"
#include "contra_frame.hpp"
#include "keep.hpp"
int main(int c,char**v){ load_rom(v[1]); loadlegal(v[2]); fast_init(); auto x=loadev(v[3]); u32 from=atoi(v[4]); int m=c>5?atoi(v[5]):10; static Nes n,t; boot(n); static const u8 D[9]={0,1,2,4,8,5,6,9,10};
 for(size_t i=0;i<x.size();i++){ frame_fast(n,x[i]); bool ns=nested; int k=0xFC-nestS; if(n.frame<from) continue; auto go=[&](u8 a,u8 b)->int{ memcpy((void*)&t,(void*)&n,sizeof t); frame_fast(t,{a,b,0,0,0}); return endcyc<0?-9999:(int)(t.cyc-endcyc); };
  int e0=go(0,0),ga=0,gb=0,ba=0,bb=0; map<int,int> HA,HB; for(u8 d:D) for(int f=0;f<4;f++){ u8 q=d|f<<6; if(keepb(n,0,q)==q){ int e=go(q,0); if(e>-9999) HA[e0-e]++; if(e>-9999&&e0-e>ga) ga=e0-e,ba=q; } if(keepb(n,1,q)==q){ int e=go(0,q); if(e>-9999) HB[e0-e]++; if(e>-9999&&e0-e>gb) gb=e0-e,bb=q; } }
  printf("f%u sunk %d | next %d, most input adds %d (%02X) + %d (%02X) -> rest %d | then",n.frame,ns?k:0,e0,ga,ba,gb,bb,e0-ga-gb); go(0,0); for(int j=1;j<m;j++){ frame_fast(t,{0,0,0,0,0}); printf(" %d",endcyc<0?-9999:(int)(t.cyc-endcyc)); } puts(""); if(getenv("SHOW")){ printf("   p1:"); for(auto&q:HA) printf(" %d",q.first); printf("\n   p2:"); for(auto&q:HB) printf(" %d",q.first); puts(""); } } }
