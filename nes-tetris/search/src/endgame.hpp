// Exact endings: from the current position, find placements, an order of pieces and landing delays that finish on an empty
// board with prescribed totals. Works at a slow level, where delaying the landing chooses the next piece.
#pragma once
#include "plan.hpp"
#include <unordered_set>
typedef int16_t i16;
struct Goal { bool any; int n; int rem[7]; int c2,c3,c4; u8 cur,next; long F; int rer; }; // any: only the empty board matters
struct EStep { u8 o; i8 x; u8 nexttype; };
struct ENode { Board b; u8 cur,next; i8 rem[7]; i16 c2,c3,c4; int par; EStep st; float v; };
static u64 ehash(const ENode&n){ u64 h=1469598103934665603ull; auto f=[&](u64 x){ h=(h^x)*1099511628211ull; h^=h>>29; }; for(int i=0;i<20;i++) f(n.b.r[i]); f(n.cur); f(n.next); for(int i=0;i<7;i++) f((u8)n.rem[i]); f((u16)n.c2); f((u16)n.c3); f((u16)n.c4); return h; }
static int popb(const Board&b){ int c=0; for(int i=0;i<20;i++) c+=pop10(b.r[i]); return c; }
// can the generator repeat a type at this spawn count? The reroll looks at the same random bits moved by one, so only sometimes.
static bool rep_ok(u8 cnt,u8 id){ static signed char T[8][7]; static bool init=false; if(!init){ init=true; memset(T,0,sizeof T); for(int ri=0;ri<32767;ri++) for(int c=0;c<8;c++) for(int t=0;t<7;t++){ int q=ri; u8 cc=c,ii=SPAWN[t]; Pick p=pick(q,cc,ii); if(p.next==SPAWN[t]) T[c][t]=1; } } return T[cnt&7][TYPEOF[id]]; }
// beam search over placements and piece order
static bool esearch(const GS&g0,const Goal&G,int W,std::vector<std::vector<EStep>>&outs,unsigned seed){
  std::vector<std::vector<ENode>> lv(1); ENode r; memset(&r,0,sizeof r); r.b=g0.b; r.cur=g0.cur; r.next=g0.next; r.par=-1;
  if(!G.any){ for(int i=0;i<7;i++) r.rem[i]=G.rem[i]; r.rem[TYPEOF[r.next]]--; r.rem[TYPEOF[G.cur]]--; for(int i=0;i<7;i++) if(r.rem[i]<0) return false; r.c2=G.c2; r.c3=G.c3; r.c4=G.c4; }
  if((popb(r.b)+4*G.n)%10) return false; lv[0].push_back(r); std::vector<Move> ms; u32 rs=seed*2654435761u+1;
  for(int t=0;t<G.n;t++){ int left=G.n-t-1; std::vector<ENode> nx; std::unordered_set<u64> seen; std::vector<ENode>&cu=lv.back(); int sumrem=std::max(0,left-2);
    for(size_t i=0;i<cu.size();i++){ GS g=g0; g.b=cu[i].b; g.cur=cu[i].cur; g.held=0; ms.clear(); moves_of(g,ms);
      for(auto&m:ms){ ENode n=cu[i]; int c; int l=place(n.b,m.o,m.x,m.y,c); if(!G.any){ if(l==2) n.c2--; if(l==3) n.c3--; if(l==4) n.c4--; if(n.c2<0||n.c3<0||n.c4<0) continue; }
        int cells=popb(n.b), lines=(cells+4*left)/10; int h=0; while(h<20&&!n.b.r[h]) h++; if(20-h>lines) continue; if(!G.any&&2*n.c2+3*n.c3+4*n.c4>lines) continue;
        double v=eval_board(n.b)+mvscore(m)*0.3; if(!G.any){ double e=n.c2-0.17*lines; v-=6*e*e; }
        n.cur=n.next; n.par=i;
        for(int ty=0;ty<7;ty++){ ENode q=n; if(!G.any){ if(left==1){ if(ty!=TYPEOF[G.cur]) continue; } else if(left==0){ if(ty!=TYPEOF[G.next]) continue; } else { if(!q.rem[ty]) continue; q.rem[ty]--; } }
          q.next=SPAWN[ty]; q.st={m.o,m.x,(u8)ty}; double w=v; if(q.next==q.cur){ if(!rep_ok(g0.cnt+t,q.cur)||(t<8&&!G.any)) continue; w-=12; } if(!G.any&&sumrem>0){ double a=sumrem/7.0,s=0; for(int k=0;k<7;k++) s+=(q.rem[k]-a)*(q.rem[k]-a); w-=1.5*s/ (1+a); }
          rs=rs*1664525u+1013904223u; q.v=w+(rs>>24)*0.02; if(left==0&&cells) continue; if(!seen.insert(ehash(q)).second) continue; nx.push_back(q); } } }
    if(nx.empty()) return false; if(nx.size()>(size_t)W){ std::nth_element(nx.begin(),nx.begin()+W,nx.end(),[](const ENode&a,const ENode&b){return a.v>b.v;}); nx.resize(W); }
    lv.push_back(std::move(nx)); }
  outs.clear(); for(size_t z=0;z<lv[G.n].size()&&z<400;z++){ std::vector<EStep> out(G.n); int i=z; for(int t=G.n;t>0;t--){ out[t-1]=lv[t][i].st; i=lv[t][i].par; } outs.push_back(out); } return true; }
// landing delays: forward sets of reachable (frames, rerolls), then a random way back
static bool etime(const GS&g0,const Goal&G,const std::vector<EStep>&st,std::vector<Move>&mv,unsigned seed){
  const int FM=9000; int n=G.n; std::vector<std::vector<u64>> R(n+1,std::vector<u64>(FM,0)); R[0][0]=1; struct Opt{ int L,y,lines,d; }; std::vector<std::vector<Opt>> op(n); GS g=g0; std::vector<u8> nxt(n),ids(n);
  for(int i=0;i<n;i++){ g.held=i?0:g0.held; Path P; int c,l=0; for(int d=0;d<90;d++){ run_path(g,st[i].o,st[i].x,d,P); if(!P.ok||P.n>180) break; Board b=g.b; l=place(b,P.o,P.x,P.y,c); bool dup=false; for(auto&o:op[i]) if(o.L==P.n) dup=true; if(!dup) op[i].push_back({P.n,P.y,l,d}); if(d+1==90||false) break; }
    if(op[i].empty()) return false; place(g.b,st[i].o,st[i].x,op[i][0].y,c); g.cur=g.next; g.next=SPAWN[st[i].nexttype]; nxt[i]=g.next; ids[i]=i?nxt[i-1]:g0.id; }
  auto step=[&](int i,int F,int r,const Opt&o,int&F2,int&r2)->bool{ int S=spawn_after(o.L,o.y,o.lines,(u16)(g0.fc+F)); if(S>255) return false; int ri=(g0.ri+F+r+S)%32767; u8 cnt=g0.cnt+i,id=ids[i]; Pick p=pick(ri,cnt,id); if(p.next!=nxt[i]) return false; F2=F+S; r2=r+p.reroll; return F2<FM&&r2<64; };
  for(int i=0;i<n;i++){ bool any=false; for(int F=0;F<FM;F++) if(u64 m=R[i][F]) while(m){ int r=__builtin_ctzll(m); m&=m-1; for(auto&o:op[i]){ int F2,r2; if(step(i,F,r,o,F2,r2)){ R[i+1][F2]|=1ull<<r2; any=true; } } }
    if(!any){ if(getenv("DBG")) printf("  dead at step %d of %d, prev %d wants %d lines %d\n",i+1,n,ids[i],nxt[i],op[i][0].lines); return false; } }
  if(!G.any&&getenv("DBG")){ int lo=-1,hi=-1; u64 m=0; for(int f=0;f<FM;f++) if(R[n][f]){ if(lo<0) lo=f; hi=f; if(f>G.F-20&&f<G.F+20) m|=R[n][f]; } printf("  timing: frames reachable %d..%d, wanted %ld; rerolls near there %016llx, wanted %d\n",lo,hi,G.F,(unsigned long long)m,G.rer); fflush(stdout); }
  int F=-1,r=-1; if(G.any){ for(int f=0;f<FM&&F<0;f++) if(R[n][f]){ F=f; r=__builtin_ctzll(R[n][f]); } } else if(G.F>=0&&G.F<FM&&G.rer>=0&&G.rer<64&&(R[n][G.F]>>G.rer&1)){ F=G.F; r=G.rer; }
  if(F<0) return false; mv.resize(n); u32 rs=seed*747796405u+2891336453u;
  for(int i=n-1;i>=0;i--){ std::vector<std::array<int,3>> c; for(size_t k=0;k<op[i].size();k++) for(int f=std::max(0,F-255);f<F;f++) if(u64 m=R[i][f]) for(int q=std::max(0,r-1);q<=r;q++) if(m>>q&1){ int F2,r2; if(step(i,f,q,op[i][k],F2,r2)&&F2==F&&r2==r) c.push_back({(int)k,f,q}); }
    rs=rs*1664525u+1013904223u; auto&a=c[(rs>>8)%c.size()]; auto&o=op[i][a[0]]; mv[i]={st[i].o,st[i].x,(i8)o.y,(u8)o.lines,0,(u8)o.L,(u8)(F-a[1]),(u8)o.d,0}; F=a[1]; r=a[2]; }
  return true; }
