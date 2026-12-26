// Move search on the model.
#pragma once
#include "game.hpp"
static u8 DT[256][16][160][4][2]; // last index: 1 = with drop points
static inline int DTM(int l,int h,int o,int k){ return std::max(DT[l][h][o][k][0],DT[l][h][o][k][1]); }
// // crash table: how many of the 6 main-loop phases leave 12 cycles of margin when k+1 lines are cleared here
static bool load_dt(const char*pre){ memset(DT,6,sizeof DT); long n=0; for(int v=0;v<2;v++){ char fn[300]; snprintf(fn,300,"%s_b1_h%d.bin",pre,v*3); FILE*f=fopen(fn,"rb"); if(!f) return false; u8 r[8]; while(fread(r,1,8,f)==8){ for(int k=0;k<4;k++) DT[r[2]][r[1]&15][r[0]][k][v]=r[4+k]; n++; } fclose(f); } return n>0; }
// extra cost of clearing k lines at a counter state: looks ahead along the counter so that the walk avoids dead ends in the danger zone
static float XC[256][16][160][4];
static void build_xc(int start){ GS g; memset(&g,0,sizeof g); g.lv=start; for(int i=0;i<17600*3;i++) line1(g); std::vector<GS> s; for(int i=0;i<17600*2+8;i++){ s.push_back(g); line1(g); } std::vector<double> f(s.size(),0.0); memset(XC,0,sizeof XC);
  for(int i=17600*2-1;i>=0;i--){ const GS&q=s[i]; bool dz=q.lv>=150&&q.lv<=188; double c[4]; double b=1e30; for(int k=0;k<4;k++){ c[k]=k+1; if(dz) c[k]+=(k==2?1:k==3?2:0); u8 t=DTM(q.lv,q.hi&15,q.lo,k); if(t<6) c[k]+=20*(6-t)/6.0; c[k]+=f[i+k+1]; b=std::min(b,c[k]); } f[i]=b; if(i<17600) for(int k=0;k<4;k++) XC[q.lv][q.hi&15][q.lo][k]=c[k]-b; } }
struct Ctl { double lam[7]={0},mu=0,clr[5]={0}; double dpen=20; double sdes=0,skap=0; int ndel=1; };
struct Node { GS g; double v,acc; int first; bool sure; };
static const u8 OS[7][5]={{0,1,2,3,99},{4,5,6,7,99},{8,9,99},{10,99},{11,12,99},{13,14,15,16,99},{17,18,99}};
static void moves_of(const GS&g,std::vector<Move>&out,int delay=0){ Path P; for(const u8*o=OS[TYPEOF[g.cur]];*o!=99;o++) for(int x=0;x<10;x++){ bool in=true; for(int k=0;k<4;k++) if((unsigned)(x+CX[*o][k])>9) in=false; if(!in) continue;
    run_path(g,*o,x,delay,P); if(!P.ok) continue; bool above=false; for(int k=0;k<4;k++) if(P.y+CY[*o][k]<0) above=true; if(above) continue;
    Board b=g.b; int c; int l=place(b,P.o,P.x,P.y,c); Move m={(u8)P.o,(i8)P.x,(i8)P.y,(u8)l,(u8)c,(u8)P.n,0,(u8)delay,0}; int s=spawn_after(P.n,P.y,l,g.fc); if(s>255) continue; m.S=s; out.push_back(m); } }
static inline double mvscore(const Move&m){ return -4.5*(20-m.y)+3.4*m.lines*m.cells; }
static inline bool apply(GS&g,const Move&m,bool*rr=0){ int c; place(g.b,m.o,m.x,m.y,c); for(int i=0;i<m.lines;i++) line1(g); g.ri+=m.S; if(g.ri>=32767) g.ri-=32767; g.fc+=m.S; g.cur=g.next; Pick p=pick(g.ri,g.cnt,g.id); g.next=p.next; if(rr)*rr=p.reroll; g.held=0; return valid(g.b,g.cur,5,0); }
struct Planner { int W=30,D=4; std::vector<Move> ms,first; std::vector<Node> cur,nx; std::vector<double> best;
  std::vector<char> ban; // set by the caller for first moves the emulator has already judged
  template<class J> bool plan(const GS&g0,const Ctl&c,std::vector<std::pair<double,Move>>&rank,J judge){
    first.clear(); rank.clear(); for(int d=0;d<c.ndel;d++){ size_t z=first.size(); moves_of(g0,first,d); if(d&&z==first.size()) break; }
    best.assign(first.size(),-1e18); cur.clear();
    auto go=[&](Node&n,const Move&m)->bool{ double r=mvscore(m)+(m.lines?c.clr[m.lines]:0); if(m.lines){ double x=XC[n.g.lv][n.g.hi&15][n.g.lo][m.lines-1]; if(n.sure){ u8 q=DTM(n.g.lv,n.g.hi&15,n.g.lo,m.lines-1); if(q<6) x-=20*(6-q)/6.0; if(x<0) x=0; } r-=c.dpen*x; } bool rr; if(!apply(n.g,m,&rr)) return false; n.acc+=r+c.lam[TYPEOF[n.g.next]]+(rr?c.mu:0); n.v=n.acc+eval_board(n.g.b); return true; };
    for(size_t i=0;i<first.size();i++){ Node n; n.g=g0; n.acc=0; n.sure=false; if(first[i].lines){ int jd=judge(first[i]); if(jd<0) continue; n.sure=jd>0; } if(c.skap) n.acc-=c.skap*fabs(first[i].S-c.sdes); if(!go(n,first[i])) continue; n.sure=false; n.first=i; best[i]=n.v-1e6; cur.push_back(n); }
    for(int d=1;d<D;d++){ nx.clear(); if(cur.size()>(size_t)W){ std::nth_element(cur.begin(),cur.begin()+W,cur.end(),[](const Node&a,const Node&b){return a.v>b.v;}); cur.resize(W); }
      for(auto&q:cur){ ms.clear(); moves_of(q.g,ms); for(auto&m:ms){ Node n=q; if(!go(n,m)) continue; if(d==D-1) best[n.first]=std::max(best[n.first],n.v); else nx.push_back(n); } }
      cur.swap(nx); }
    for(size_t i=0;i<first.size();i++) if(best[i]>-1e17) rank.push_back({best[i],first[i]});
    std::sort(rank.begin(),rank.end(),[](auto&a,auto&b){return a.first>b.first;}); return !rank.empty(); } };
