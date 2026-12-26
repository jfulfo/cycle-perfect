// plant MOVIE:LEVEL SECS SEED NMAX OUT: TEST of the card search. On the processor, without any cut: random plays by the rule; from every position (frame 900 on) in which all four ghosts have just chosen together, all continuations of 160 frames.
// Events with full ways, or one way short with 6 or more ghost steps, are written as lines: frame, ways missing, ghost steps, root digits (choices up to frame 480), all digits. Then the card must find them (checkplant).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <string>
#include <vector>
#include <set>
#include <time.h>
#include "play.h"
#include "conv.h"
#include "hrule.h"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); }
static u8 J4[4]={4,8,2,1}; static Tab T; static S st; struct N{ S s; Hs h; short f,nc,n480; u8 p[120]; }; static FILE*O; static std::set<std::string> seen; static long nev,sub,noghost; static int NM; static long cnt[12];
static bool one(N&x,Ev&e){ int d=step(x.s,&T,J4[x.h.want],e); x.f++; if(x.f==480) x.n480=x.nc; if(!d&&e.t0==15&&e.en&&e.half==1){ int w=e.ways&255,m=10-(w&3)-(w>>2&3)-(w>>4&3)-(w>>6&3); noghost++; if(!ghoston(x.s,&T,J4[x.h.want])) return !d&&x.s.dots<244; noghost--; if(m<0) m=11; cnt[m]++; if(x.f<=NM&&m<=(e.mv<6?0:1)){ std::string a; for(int i=0;i<x.nc;i++) a+=(char)('0'+x.p[i]); if(seen.insert(a).second){ fprintf(O,"%d %d %d %s %s\n",x.f,m,e.mv,a.substr(0,x.n480).c_str(),a.c_str()); fflush(O); nev++; } } } return !d&&x.s.dots<244; }
static void go(N x,int end){ while(x.f<end){ int o[4],k,m=h_opts(x.s,&T,x.h,o,k); for(int i=m-1;i>0;i--){ N y=x; y.h.want=o[i]; y.p[y.nc++]=i; Ev e; if(one(y,e)) go(y,end); } if(m>1){ x.h.want=o[0]; x.p[x.nc++]=0; } Ev e; if(!one(x,e)) return; } }
int main(int c,char**v){ o_init(); std::string mv=v[1]; size_t p=mv.rfind(':'); int L=atoi(mv.c_str()+p+1); mv.resize(p); G g; static u8 buf[400000]; if(o_seed(mv.c_str(),L,&g,buf,400000)<0||!toS(g,st)) return 1; mktab(T,g); int secs=atoi(v[2]); u32 r=atoi(v[3])*7919+1; NM=atoi(v[4]); O=fopen(v[5],"w"); time_t t0=time(0); const size_t CAP=15000;
  while(time(0)-t0<secs){ std::vector<N> A(1),B; memset(&A[0],0,sizeof(N)); A[0].s=st; h_init(st,A[0].h); for(int f=0;f<NM-40&&A.size()&&time(0)-t0<secs;f++){ B.clear(); for(auto&n:A){ int o[4],k; N x=n; int m=h_opts(x.s,&T,x.h,o,k); for(int i=0;i<m;i++){ N y=x; if(m>1){ y.h.want=o[i]; y.p[y.nc++]=i; } Ev e; if(!one(y,e)||y.nc>110) continue; if(f>900&&e.t0==15&&!y.s.a6){ sub++; go(y,std::min(NM,y.f+160)); } B.push_back(y); } } A.swap(B); if(A.size()>CAP*1.3){ size_t w=A.size(); for(size_t i=0;i<CAP;i++) std::swap(A[i],A[i+rnd(r)%(w-i)]); A.resize(CAP); } } }
  printf("events without a ghost on the energizer %ld; subtrees %ld, events by missing ways:",noghost,sub); for(int i=0;i<11;i++) printf(" %ld",cnt[i]); printf("; written %ld\n",nev); }
