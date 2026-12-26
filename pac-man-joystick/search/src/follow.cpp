// follow MOVIE:LEVEL FROM TO: does the movie's path from frame FROM on belong to the tree of the human rule? Keeps all rule plays that agree with it in Pac-Man's position in every frame; says where the last one leaves
#include <stdio.h>
#include <stdlib.h>
#include <string>
#include <vector>
#include "play.h"
#include "conv.h"
#include "hrule.h"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); }
static u8 J4[4]={4,8,2,1}; static u8 buf[400000]; struct N{ S s; Hs h; };
int main(int c,char**v){ o_init(); std::string mv=v[1]; size_t p=mv.rfind(':'); int L=atoi(mv.c_str()+p+1); mv.resize(p); static G g; static S st; static Tab T; if(o_seed(mv.c_str(),L,&g,buf,400000)<0||!toS(g,st)) return 1; mktab(T,g); int F=atoi(v[2]),E=atoi(v[3]); std::vector<S> P(E+1); P[0]=st; for(int f=0;f<E;f++){ Ev e; P[f+1]=P[f]; if(step(P[f+1],&T,buf[f]&15,e)){ E=f; break; } }
 for(int a=F;a<E;a++){ N x; x.s=P[a]; h_init(x.s,x.h); int w=x.s.pd&3; for(int k=0;k<4;k++) if(a&&(buf[a-1]&15)==J4[k]) w=k; x.h.want=w; x.h.lastd=x.s.pd&3; x.h.ll=x.s.pl; x.h.lh=x.s.ph; x.h.paused=x.s.a4!=0; std::vector<N> A(1,x),B; int f=a; for(;f<E&&A.size();f++){ B.clear(); for(auto&n:A){ int o[4],k; N y=n; int m=h_opts(y.s,&T,y.h,o,k); for(int i=0;i<m;i++){ N z=y; if(m>1) z.h.want=o[i]; Ev e; step(z.s,&T,J4[z.h.want],e); const S&q=P[f+1]; if(z.s.px==q.px&&z.s.py==q.py) B.push_back(z); } } A.swap(B); }
  if(A.size()){ printf("from frame %d on the path obeys the rule to frame %d\n",a,E); break; } int t=f-1; printf("from %d: leaves at frame %d (Pac-Man %02X,%02X tile %02X,%02X moving %d, stick",a,f,P[t].px,P[t].py,P[t].pl,P[t].ph,P[t].pd&3); for(int z=t-10;z<t+6&&z<E;z++) printf("%s%d",z==t?" >":" ",buf[z]&15); puts(")"); a=t; } }
