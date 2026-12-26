// pgraph: Pac-Man's exact movement without ghosts, reduced to "enter a tile from a neighbour".
// Full state (l,h,cur direction,4D30,4D3C); inputs: none,U,D,L,R per half-step. Output: classes and least number of moving half-steps between them.
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cstdlib>
typedef uint8_t u8; struct M{ u8 mem[0x1000]; };
#define MB(m,a) ((m)->mem[(a)-0x4000])
#include <map>
#include <vector>
#include <tuple>
#include <queue>
using namespace std;
static u8 T[0x400],COLR[0x400]; static const int VL[4]={0,1,0,-1},VH[4]={-1,0,1,0};
static int taddr(u8 l,u8 h){ return 0x40+((u8)(h-0x20)*32&0x3ff)+(u8)(l-0x20); }
static u8 tl(u8 l,u8 h){ int a=taddr(l,h); return a<0x400?T[a]:COLR[a-0x400]; }
struct P{ u8 l,h,cur,d,w; bool operator<(const P&o)const{return tie(l,h,cur,d,w)<tie(o.l,o.h,o.cur,o.d,o.w);} };
static int tL(const P&p){return (p.l>>3)+0x20;} static int tH(const P&p){return (p.h>>3)+0x1e;}
static bool wall(const P&p,int k){ return (tl(tL(p)+VL[k],tH(p)+VH[k])&0xC0)==0xC0; }
// one moving half-step; returns false if nothing moved
static bool step(P&p,int k){ int h=tH(p);
  if(h<0x21||h>=0x3b){ if(k==2){p.d=2;p.cur=2;} else if(k==0){p.d=0;p.cur=0;} }
  else { int nx; bool use=false; if(k>=0){ p.w=k; nx=k; } else nx=p.cur;
    int q=(p.d&1?p.l:p.h)&7;
    if(wall(p,nx)){ if(k<0){ if(q==4) return false; use=true; p.d=p.w; } else if(wall(p,p.cur)&&q==4) return false; } else use=true;
    if(use){ p.cur=nx; if(k>=0) p.d=p.w; } }
  u8 l=p.l+VL[p.cur],hh=p.h+VH[p.cur]; if(p.d&1){ int q=hh&7; if(q<4) hh++; else if(q>4) hh--; } else { int q=l&7; if(q<4) l++; else if(q>4) l--; } p.l=l; p.h=hh; return true; }
int main(int c,char**v){ static M m; FILE*f=fopen(v[1],"rb"); fread(&m,sizeof m,1,f); memcpy(T,m.mem,0x400); memcpy(COLR,m.mem+0x400,0x400);
  P s0{MB(&m,0x4D08),MB(&m,0x4D09),2,MB(&m,0x4D30),MB(&m,0x4D3C)};
  typedef tuple<int,int,int> K; // tile, previous tile (0 start), fruit flag 1 = touched the fruit pixel moving right
  map<K,int> id; vector<K> ks; map<pair<P,int>,int> seen; vector<pair<P,int>> q; auto cls=[&](K k){ auto it=id.find(k); if(it!=id.end()) return it->second; int n=ks.size(); id[k]=n; ks.push_back(k); return n; };
  auto tid=[&](const P&p){ return tH(p)*64+tL(p)-0x20; };
  int c0=cls(K(tid(s0),0,0)); q.push_back({s0,c0}); seen[q[0]]=0; map<pair<int,int>,int> arc; long pix=0;
  for(size_t i=0;i<q.size();i++){ auto [p,ci]=q[i]; int t=tid(p); map<P,int> dist; queue<P> b; dist[p]=0; b.push(p); while(!b.empty()){ P x=b.front(); b.pop(); int dx=dist[x]; pix++;
      for(int k=-1;k<4;k++){ P y=x; step(y,k); if(y.l==x.l&&y.h==x.h&&!(y<x)&&!(x<y)) continue; int ty=tid(y); int cj=-1; if(ty!=t) cj=cls(K(ty,t,0)); else if(y.h==0x80&&y.l==0x94&&!(x.h==0x80)) cj=cls(K(ty,t,1));
        if(cj>=0){ auto a=make_pair(ci,cj); auto it=arc.find(a); if(it==arc.end()||it->second>dx+1) arc[a]=dx+1; pair<P,int> n{y,cj}; if(!seen.count(n)){ seen[n]=1; q.push_back(n); } }
        else if(!dist.count(y)&&dx<20){ dist[y]=dx+1; b.push(y); } } } }
  fprintf(stderr,"%zu full entry states, %zu classes, %zu arcs, %ld pixel states\n",q.size(),ks.size(),arc.size(),pix);
  FILE*o=fopen(v[2],"w"); for(size_t i=0;i<ks.size();i++){ auto [t,pt,fl]=ks[i]; int L=(t&63)+0x20,H=t>>6; int a=taddr(L,H); int d=a<0x400?(T[a]==0x10?1:T[a]==0x14?2:0):0; if(H<0x21||H>=0x3b) d=0; int fr=fl||(L==0x32&&H==0x2e&&pt&&(pt>>6)==0x2d); fprintf(o,"n %zu %d %d %d %d %d\n",i,L,H,pt,d,fr); }
  for(auto&a:arc) fprintf(o,"a %d %d %d\n",a.first.first,a.first.second,a.second); fclose(o); }
