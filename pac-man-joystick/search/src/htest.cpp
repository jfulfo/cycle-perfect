// htest MOVIE:LEVEL PLAYS SEED: idea 1. Random plays by the rule from the first frame of the level (model), then for every push the window measured on the path itself:
// the earliest and the latest frame for which the play is the same in every frame. Kinds: turn at a junction or corner, turning back in the pause after a ghost, start direction.
// Then all pushes at once, each at a random place inside its window: same play? (model and exact emulator). For comparison: windows of turning back in a corridor at random places.
#include <stdio.h>
#include <stdlib.h>
#include <string>
#include <vector>
#include <map>
#include "play.h"
#include "conv.h"
#include "hrule.h"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); int o_first(int); void o_after(int lev,const u8*in,int n,void*out,int*sc); int o_msize(void); }
static u8 J4[4]={4,8,2,1}; static Tab T; static S st; static u32 rs; static int R(int n){ return rnd(rs)%n; }
struct Push{ int f,d,kind,lo,hi; };
static bool eq(const S&a,const S&b){ if(a.px!=b.px||a.py!=b.py||a.dots!=b.dots||a.a6!=b.a6||a.pd!=b.pd||a.pv!=b.pv||a.c9d!=b.c9d||a.r!=b.r) return false; for(int n=0;n<4;n++) if(a.g[n].x!=b.g[n].x||a.g[n].y!=b.g[n].y||a.g[n].nd!=b.g[n].nd) return false; return true; }
int main(int c,char**v){ o_init(); std::string mv=v[1]; size_t p=mv.rfind(':'); int L=atoi(mv.c_str()+p+1); mv.resize(p); G g; static u8 buf[400000]; if(o_seed(mv.c_str(),L,&g,buf,400000)<0||!toS(g,st)) return 1; mktab(T,g); int NP=atoi(v[2]); rs=atoi(v[3])*7919+1;
  std::map<int,std::vector<int>> W; long all=0,same=0,emu=0,emuok=0,len=0,turns=0; std::vector<int> rev; for(int q=0;q<NP;q++){ // a play of 400-1500 frames, keep trying until it lives
    std::vector<int> joy; std::vector<Push> P; std::vector<S> path; int want=600+R(900); for(int t=0;t<100000;t++){ S s=st; Hs h; h_init(s,h); Ev e; joy.clear(); P.clear(); path.clear(); int prev=-1; bool dead=false; path.push_back(s); while((int)joy.size()<want){ int o[4],kind,n=h_opts(s,&T,h,o,kind); int back=0; if(n>1) h.want=o[R(n)]; if(prev!=h.want){ P.push_back({(int)joy.size(),h.want,kind?kind:3,0,0}); prev=h.want; } joy.push_back(h.want); if(step(s,&T,J4[h.want],e)||s.pd<0){ dead=true; break; } path.push_back(s); } if(!dead) break; }
    if((int)path.size()<=want){ puts("no play"); return 1; } const int N=want; len+=N; turns+=P.size();
    auto run=[&](const std::vector<int>&at,int from,int to){ S s=path[from]; Ev e; int j=0; while(j+1<(int)P.size()&&at[j+1]<=from) j++; for(int f=from;f<to;f++){ while(j+1<(int)P.size()&&at[j+1]<=f) j++; if(step(s,&T,J4[P[j].d],e)||!eq(s,path[f+1])) return false; } return true; };
    std::vector<int> at; for(auto&x:P) at.push_back(x.f); for(size_t k=0;k<P.size();k++){ int nx=k+1<P.size()?P[k+1].f:N; int pv=k?P[k-1].f+1:0; int a=P[k].f,b=a; auto b2=at; while(a-1>=pv&&k){ b2[k]=a-1; if(!run(b2,std::max(0,a-2),std::min(N,nx+0))) break; a--; } b2=at; while(b+1<nx){ b2[k]=b+1; if(!run(b2,std::max(0,P[k].f-1),std::min(N,nx+60))) break; b++; } P[k].lo=a; P[k].hi=b; }
    for(size_t k=1;k<P.size();k++) if(P[k].lo<=P[k-1].hi) P[k].lo=P[k-1].hi+1; for(size_t k=0;k<P.size();k++) if(P[k].hi<N-40) W[P[k].kind].push_back(P[k].hi-P[k].lo+1);
    for(int t=0;t<50;t++){ auto b2=at; for(size_t k=1;k<P.size();k++) b2[k]=P[k].lo+(P[k].hi>P[k].lo?R(P[k].hi-P[k].lo+1):0); all++; same+=run(b2,0,N); if(t<2){ static u8 in[4000]; int j=0; for(int f=0;f<N;f++){ while(j+1<(int)P.size()&&b2[j+1]<=f) j++; in[f]=J4[P[j].d]; } static std::vector<u8> M; M.resize(o_msize()); int sc; o_after(L,in,N,&M[0],&sc); /* cpu state then memory */ emu++; const u8*m=0; for(size_t z=0;z+0x1000<M.size();z++){} extern size_t memoff; m=&M[memoff]; const S&z=path[N]; bool ok=m[0xd08]==z.px&&m[0xd09]==z.py&&m[0xe0e]==z.dots; for(int n=0;n<4;n++) ok&=m[0xd00+2*n]==z.g[n].x&&m[0xd01+2*n]==z.g[n].y; emuok+=ok; } }
    // turning back in a corridor: at a random frame, how many neighbouring frames give the same play 40 frames later
    { int f=100+R(N-200); auto play=[&](int x){ S s=path[f-20]; Ev e; int j=0; std::vector<S> o; for(int i=f-20;i<f+60;i++){ while(j+1<(int)P.size()&&at[j+1]<=i) j++; int d=i<x?P[j].d:(path[f].pd&3)^2; if(step(s,&T,J4[d],e)) break; o.push_back(s); } return o; }; auto a=play(f); int w=1; for(int s=-1;s<=1;s+=2) for(int x=f+s;abs(x-f)<18;x+=s){ auto b=play(x); if(b.size()!=a.size()||a.empty()||!eq(a.back(),b.back())) break; w++; } rev.push_back(w); } }
  const char*nm[4]={"?","start","turning back in the pause","turn"}; printf("level %d: %d plays, %ld frames, %ld pushes (one in %.0f frames)\n",L,NP,len,turns,(double)len/turns); for(auto&z:W){ auto&w=z.second; std::sort(w.begin(),w.end()); int n=w.size(),b[6]={0}; for(int x:w) b[x<4?0:x<6?1:x<8?2:x<12?3:x<16?4:5]++; printf("%s: %d, window smallest %d, 1%% %d, 5%% %d, median %d; below 4: %d, 4-5: %d, 6-7: %d, 8-11: %d, 12-15: %d, 16 or more: %d\n",nm[z.first],n,w[0],w[n/100],w[n/20],w[n/2],b[0],b[1],b[2],b[3],b[4],b[5]); }
  std::sort(rev.begin(),rev.end()); printf("turning back in a corridor at a random place: median window %d, 90%% at most %d\n",rev[rev.size()/2],rev[rev.size()*9/10]); printf("all pushes moved inside their windows at once: same play in %ld of %ld (model); exact emulator ends in the same place in %ld of %ld\n",same,all,emuok,emu); }
