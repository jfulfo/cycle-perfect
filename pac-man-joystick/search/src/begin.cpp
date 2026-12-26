// begin MOVIE:LEVEL FMAX OUT [EAT=2]: every play by the human rule (no waits) from the level's FIRST frame whose first energizer brings EAT ghosts within its blue time (last one eaten before frame FMAX). For each: goes on by "straight on" until all four are out, no eyes, not blue, and says whether all four choose together in the next 160 such frames and with how many ghost steps at most.
// OUT: one line each: frame of the last ghost eaten, dots, choose together (1/0), most ghost steps, digits of the choices
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <string>
#include <algorithm>
#include <map>
#include "play.h"
#include "conv.h"
#include "hrule.h"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); }
static u8 J4[4]={4,8,2,1}; static Tab T; static S st; struct N{ S s; Hs h; short f,nc; u8 en,ea; char p[130]; }; static int MF,EAT; static FILE*O; static long nodes,en1,ate[5],good[10],inst; static std::map<int,long> byf;
static void done(const N&x0){ N x=x0; x.h.mw=x.h.nw; int seen=0,ok=0,mx=0; for(int f=x.f;f<x0.f+700;f++){ int o[6],k,m=h_opts(x.s,&T,x.h,o,k); if(m>1) h_take(x.h,k,o[0]); Ev e; if(step(x.s,&T,J4[x.h.want],e)||x.s.dots>=244) break; const S&s=x.s; if(s.a4||s.a6||s.g[0].st!=1||s.g[1].st!=1||s.g[2].st!=1||s.g[3].st!=1||s.g[0].eye||s.g[1].eye||s.g[2].eye||s.g[3].eye) continue; seen++; if(e.t0==15){ ok++; mx=std::max(mx,e.mv); } if(seen>=160) break; } int st=ok>0; inst+=st; good[st?mx:0]++; if(st) byf[x0.f/20*20]++; if(st) fprintf(O,"%d %d %d %d %.*s %d %d\n",x0.f,x0.s.dots,st,mx,x0.nc,x0.p,x0.h.nw,x0.h.wt[0]); }
static void go(N x){ for(;;){ nodes++; int o[6],k,m=h_opts(x.s,&T,x.h,o,k); if(m<1) m=1; for(int i=m-1;i>=0;i--){ N y=x; if(m>1&&h_take(y.h,k,o[i])&&y.nc<129) y.p[y.nc++]='0'+i; Ev e; int d=step(y.s,&T,J4[y.h.want],e); h_after(y.h,e.wall); y.f++; bool stop=d||y.f>=MF||y.s.dots>=244; if(!d){ if(e.en){ if(y.en) stop=true; else { y.en=1; en1++; } } if(e.eat){ y.ea++; if(y.ea==EAT){ done(y); stop=true; } } if(y.en&&!y.s.a6&&!y.s.a4&&!stop){ ate[y.ea]++; stop=true; } } if(i==0){ if(stop) return; x=y; } else if(!stop) go(y); } } }
int main(int c,char**v){ setbuf(stdout,0); o_init(); std::string mv=v[1]; size_t p=mv.rfind(':'); int L=atoi(mv.c_str()+p+1); mv.resize(p); static G g; static u8 buf[400000]; if(o_seed(mv.c_str(),L,&g,buf,400000)<0||!toS(g,st)) return 1; mktab(T,g); MF=atoi(v[2]); O=fopen(v[3],"w"); EAT=c>4?atoi(v[4]):2; N a; memset(&a,0,sizeof a); a.s=st; h_init(st,a.h); a.h.mw=getenv("WAITS")?atoi(getenv("WAITS")):0; go(a); fclose(O); long all=0; for(int i=0;i<10;i++) all+=good[i]; printf("level %d, last ghost before frame %d: %ld frames played; first energizer eaten in %ld plays; blue time over with 0/1 ghosts eaten %ld/%ld; %d ghosts eaten %ld; then all four choose together within 160 frames %ld; by most ghost steps in such a frame 4: %ld 5: %ld 6: %ld 7: %ld 8: %ld\n by frame:",L,MF,nodes,en1,ate[0],ate[1],EAT,all,inst,good[4],good[5],good[6],good[7],good[8]); for(auto&z:byf) printf(" %d:%ld",z.first,z.second); puts(""); }
