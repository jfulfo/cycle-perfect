// htree MOVIE:LEVEL CAP [MAXF]: size of the complete tree of plays by the rule, from the first frame of the level; equal positions merged. Beyond CAP a random sample is kept and the size is estimated.
#include <stdio.h>
#include <stdlib.h>
#include <string>
#include <vector>
#include <unordered_set>
#include <algorithm>
#include "play.h"
#include "conv.h"
#include "hrule.h"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); }
static u8 J4[4]={4,8,2,1}; static Tab T; static S st; struct N{ S s; Hs h; };
static u64 hs(const N&n){ const u32*p=(const u32*)&n; u64 x=1469598103934665603ull; S t=n.s; t.idle=0; for(size_t i=0;i<sizeof(S)/4;i++) x=(x^((const u32*)&t)[i])*0x100000001b3ull,x^=x>>31; return (x^((n.h.want&7)|n.h.paused<<4))*0x9E3779B97F4A7C15ull; }
int main(int c,char**v){ o_init(); setbuf(stdout,0); std::string mv=v[1]; size_t p=mv.rfind(':'); int L=atoi(mv.c_str()+p+1); mv.resize(p); G g; static u8 buf[400000]; if(o_seed(mv.c_str(),L,&g,buf,400000)<0||!toS(g,st)) return 1; mktab(T,g); size_t CAP=atol(v[2]); int MF=c>3?atoi(v[3]):2000; std::vector<N> A(1),B; A[0].s=st; h_init(st,A[0].h); double scale=1; u32 r=77; u64 dead=0; printf("%zu bytes\n",sizeof(N));
  for(int f=0;f<MF&&!A.empty();f++){ B.clear(); for(auto&n:A){ int o[4],k; N x=n; int m=h_opts(x.s,&T,x.h,o,k); for(int i=0;i<m;i++){ N y=x; if(m>1) y.h.want=o[i]; Ev e; if(step(y.s,&T,J4[y.h.want],e)){ dead++; continue; } B.push_back(y); } } A.swap(B);
    if(f%16==15){ std::unordered_set<u64> z; z.reserve(A.size()*2); size_t w=0,b=A.size(); for(size_t i=0;i<b;i++) if(z.insert(hs(A[i])).second) A[w++]=A[i]; A.resize(w); if(f%48==47) printf("frame %d: positions %.3g (kept %zu of %zu before merging)%s\n",f+1,scale*w,w,b,scale>1?" ESTIMATE":" complete"); if(w>CAP){ for(size_t i=0;i<CAP;i++) std::swap(A[i],A[i+rnd(r)%(w-i)]); A.resize(CAP); scale*=(double)w/CAP; } } } }
