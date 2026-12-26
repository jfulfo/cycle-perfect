// win MOVIE:LEVEL N: which pushes of a machine play are tight? First every push that can be left out without changing the play (Pac-Man, all ghosts, dots, every frame) is left out, then each remaining one gets its window: the frames in which it can come, the others fixed, with the play the same to the end.
// kind: turn (90 degrees), BACK (turning back in a corridor), pause (while the points of an eaten ghost stand), wall (starting again from a wall)
#include <stdio.h>
#include <stdlib.h>
#include <string>
#include <vector>
#include <algorithm>
#include "play.h"
#include "conv.h"
#include "hrule.h"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); }
static Tab T; static u8 in[400000]; struct Q{ int f,d; };
static bool eq(const S&a,const S&b){ if(a.px!=b.px||a.py!=b.py||a.dots!=b.dots||a.a6!=b.a6||a.c9d!=b.c9d||a.r!=b.r||a.a4!=b.a4) return false; for(int n=0;n<4;n++) if(a.g[n].x!=b.g[n].x||a.g[n].y!=b.g[n].y||a.g[n].nd!=b.g[n].nd) return false; return true; }
int main(int c,char**v){ setbuf(stdout,0); o_init(); std::string mv=v[1]; size_t p=mv.rfind(':'); int L=atoi(mv.c_str()+p+1); mv.resize(p); static G g; static S st; if(o_seed(mv.c_str(),L,&g,in,400000)<0||!toS(g,st)){ puts("no seed"); return 1; } mktab(T,g); int N=atoi(v[2]);
 std::vector<S> P(N+1); std::vector<int> en,eat; P[0]=st; for(int f=0;f<N;f++){ Ev e; P[f+1]=P[f]; if(step(P[f+1],&T,in[f]&15,e)){ printf("dies at %d\n",f); return 1; } if(e.en) en.push_back(f+1); if(e.eat) eat.push_back(f+1); if(f==N-1) printf("frame %d: energizer %d, all four choose %d, ghost on it %d, dots %d\n",N,e.en,e.t0==15,ghoston(P[N],&T,in[f]&15),P[N].dots); }
 std::vector<Q> A; for(int f=0;f<N;f++) if(!f||(in[f]&15)!=A.back().d) A.push_back({f,in[f]&15}); size_t raw=A.size();
 auto ok=[&](const std::vector<Q>&B,int from,int to){ S s=P[from]; Ev e; size_t j=0; for(int f=from;f<to;f++){ while(j+1<B.size()&&B[j+1].f<=f) j++; if(step(s,&T,B[j].d,e)||!eq(s,P[f+1])) return false; } return true; };
 for(bool ch=true;ch;){ ch=false; for(size_t i=A.size()-1;i>0;i--){ auto B=A; int f=B[i].f; B.erase(B.begin()+i); if(ok(B,f,N)){ A=B; ch=true; } } }
 printf("%s level %d: %zu stick changes, %zu needed; energizers at",mv.c_str(),L,raw,A.size()-1); for(int x:en) printf(" %d",x); printf(", ghosts eaten at"); for(int x:eat) printf(" %d",x); puts(""); int e1=en.size()?en[0]:N,last=eat.size()?0:0; for(int x:eat) if(x<N) last=x; int H[3][5]={{0}},B0[3]={0},mn[3]={999,999,999};
 for(size_t k=1;k<A.size();k++){ int a=A[k].f,b=a,pv=A[k-1].f+1,nx=k+1<A.size()?A[k+1].f:N; for(;a-1>=pv;a--){ auto B=A; B[k].f=a-1; if(!ok(B,a-1,N)) break; } for(;b+1<nx;b++){ auto B=A; B[k].f=b+1; if(!ok(B,A[k].f,N)) break; } int w=b-a+1; const S&s=P[b]; int d=A[k].d==4?0:A[k].d==8?1:A[k].d==2?2:3,m=s.pd&3; const char*kd=A[k].d==0?"release":s.a4?"pause":d==(m^2)?"BACK":d==m?"same":"turn"; int z=b<e1?0:b<last?1:2; H[z][w<4?0:w<6?1:w<8?2:w<12?3:4]++; if(d==(m^2)&&!s.a4&&A[k].d) B0[z]++; mn[z]=std::min(mn[z],w); if(getenv("LIST")) printf("  %zu %s %s frames %d-%d window %d at %02X,%02X dots %d\n",k,kd,A[k].d==1?"up":A[k].d==2?"left":A[k].d==4?"right":A[k].d==8?"down":"none",a,b,w,s.pl,s.ph,s.dots); }
 const char*nm[3]={"before the first energizer","from it to the last ghost eaten","after that to the event"}; for(int z=0;z<3;z++) printf("%s: smallest %d; windows 1-3: %d, 4-5: %d, 6-7: %d, 8-11: %d, 12+: %d; turning back in a corridor %d\n",nm[z],mn[z],H[z][0],H[z][1],H[z][2],H[z][3],H[z][4],B0[z]); }
