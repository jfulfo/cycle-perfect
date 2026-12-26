// cuttest MOVIE:LEVEL NMAX FROM: does a cut lose a good event? The whole tree on the processor (env WAITS). Nothing is cut; a play is only MARKED where the card's cuts would drop it (every 8 frames, as on the card). Then every event with a ghost on the energizer is counted, marked or not, by its ways out.
// The cuts promise to keep: full ways; and with 6 or more ghost steps also those in which at least two of the three other ghosts have three ways.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <string>
#include <vector>
#include <map>
#include "play.h"
#include "conv.h"
#include "hrule.h"
#include "kdfs.cu"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); }
static u8 J4[4]={4,8,2,1}; static Tab T; static S st; struct N{ S s; Hs h; short f; u8 mark; };
static Reach Q; static void mkreach(const Tab&T){ memset(&Q,0,sizeof Q); auto id=[](int l,int h){ return (h&63)<<6|(l&63); }; auto nb=[&](int l,int h){ return T.nb[(h&127)*128+(l&127)]; }; static u32 X[2][5][4*4096]; for(int e=0;e<4;e++){ memset(Q.en[e],255,4096); std::vector<int> q; int l0=e<2?0x24:0x38,h0=(e&1)?0x3a:0x21; q.push_back(h0<<8|l0); Q.en[e][id(l0,h0)]=0; for(size_t i=0;i<q.size();i++){ int h=q[i]>>8,l=q[i]&255; for(int k=0;k<4;k++){ if(nb(l,h)>>k&1) continue; int l2=l+VL[k],h2=h+VH[k]; if(h2<0x21||h2>=0x3b||l2<0x20||l2>=0x40||Q.en[e][id(l2,h2)]!=255) continue; Q.en[e][id(l2,h2)]=Q.en[e][id(l,h)]+1; q.push_back(h2<<8|l2); } } }
    auto fw=[&](int l,int h){ return !(nb(l,h)&15); }; for(int b=1;b<=31;b++){ int z=b&1; for(int h=0x21;h<0x3b;h++) for(int l=0x20;l<0x40;l++) for(int d=0;d<4;d++){ int i=d*4096+id(l,h); int y=l+VL[d],w=h+VH[d]; const bool nc=nb(l,h)&0x10; for(int q=0;q<5;q++) X[z][q][i]=0; if((nb(l,h)>>d&1)) continue; if(w<0x21||w>=0x3b||(nb(l,h)&0x20)){ for(int q=0;q<5;q++) X[z][q][i]=1; } else if(b==1){ X[z][0][i]=!nc&&fw(y,w); for(int q=0;q<4;q++) X[z][1+q][i]=!nc&&l==(q<2?0x24:0x38)&&h==((q&1)?0x3a:0x21); } else for(int k=0;k<4;k++){ if(k==(d^2)||(nc&&k!=d)||(nb(y,w)>>k&1)) continue; for(int q=0;q<5;q++) X[z][q][i]|=X[z^1][q][k*4096+id(y,w)]; } for(int q=0;q<5;q++) Q.w[q][i]|=X[z][q][i]<<(b-1); } } }
static int ONLY=getenv("ONLY")?1:0; static int MF,WIDE=getenv("WIDE")?1:0; static long nodes,cut,ev[3][2]; static std::map<std::string,long> lost,kept;
static bool one(N&x){ Ev e; int d=step(x.s,&T,J4[x.h.want],e); h_after(x.h,e.wall); x.f++; nodes++; if((!ONLY||x.f==MF)&&!d&&e.t0==15&&e.en&&e.half==1&&ghoston(x.s,&T,J4[x.h.want])){ int w=e.ways&255,a[4]={w&3,w>>2&3,w>>4&3,w>>6&3},three=0,miss=10-a[0]-a[1]-a[2]-a[3]; for(int i=0;i<4;i++) three+=a[i]==3; int cls=miss<=0?0:((WIDE||e.mv>=6)&&three>=2)?1:2; ev[cls][x.mark]++; char b[120]; sprintf(b,"class %d: ways %d%d%d%d ghost steps %d",cls,a[0],a[1],a[2],a[3],e.mv); (x.mark?lost:kept)[b]++; if(x.mark&&cls<2) printf("LOST n %d %s dots %d waits %d (%d,%d) marked\n",x.f,b,x.s.dots,x.h.nw,x.h.wt[0],x.h.wt[1]); }
 if(d||x.f>=MF||x.s.dots>=244||(e.en&&!alldots(x.s))) return false; if(!x.mark&&x.s.a6&&!x.s.a4&&x.f+x.s.cb/2+7>MF&&!e.en) x.mark=1,cut++; return true; }
static void go(N x){ for(;;){ if(!x.mark&&(x.f&7)==0&&MF-x.f<=(ONLY?180:130)&&hopeless(x.s,&T,&Q,MF-x.f,WIDE?2:1,ONLY)) x.mark=1,cut++; int o[6],k,m=h_opts(x.s,&T,x.h,o,k); for(int i=m-1;i>0;i--){ N y=x; h_take(y.h,k,o[i]); if(one(y)) go(y); } if(m>1) h_take(x.h,k,o[0]); if(!one(x)) return; } }
int main(int c,char**v){ setbuf(stdout,0); o_init(); std::string mv=v[1]; size_t p=mv.rfind(':'); int L=atoi(mv.c_str()+p+1); mv.resize(p); static G g; static u8 buf[400000]; if(o_seed(mv.c_str(),L,&g,buf,400000)<0||!toS(g,st)) return 1; mktab(T,g); mkreach(T); MF=atoi(v[2]); int F=atoi(v[3]); N a; memset(&a,0,sizeof a); h_init(st,a.h); for(int f=0;f<F;f++){ Ev e; if(step(st,&T,buf[f]&15,e)) return 1; } if(F){ int w=st.pd&3; for(int k=0;k<4;k++) if((buf[F-1]&15)==J4[k]) w=k; a.h.want=w; a.h.lastd=st.pd&3; a.h.ll=st.pl; a.h.lh=st.ph; a.h.paused=st.a4!=0; } a.h.mw=getenv("WAITS")?atoi(getenv("WAITS")):0; a.s=st; a.f=F; go(a);
 printf("level %d, frames %d to %d, waits %d: %ld frames, marked %ld times\n full ways: kept %ld lost %ld | two others with three ways and 6+ steps: kept %ld lost %ld | the rest (no promise): kept %ld lost %ld\n",L,F,MF,a.h.mw,nodes,cut,ev[0][0],ev[0][1],ev[1][0],ev[1][1],ev[2][0],ev[2][1]); for(auto&z:kept) if(z.first[6]<'2') printf("  kept %s x%ld\n",z.first.c_str(),z.second); }
