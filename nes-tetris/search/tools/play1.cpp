// First player: greedy beam search on the model, played on the emulator, model checked at each piece.
#include "game.hpp"
#include <chrono>
struct Node { GS g; double v; int first; float acc; };
static int W=40,D=3;
struct Cand { Move m; };
static void moves_of(const GS&g,std::vector<Move>&out){ out.clear(); static const u8 os[7][5]={{0,1,2,3,99},{4,5,6,7,99},{8,9,99},{10,99},{11,12,99},{13,14,15,16,99},{17,18,99}};
  Path P; for(const u8*o=os[TYPEOF[g.cur]];*o!=99;o++) for(int x=0;x<10;x++){ bool in=true; for(int k=0;k<4;k++) if((unsigned)(x+CX[*o][k])>9) in=false; if(!in) continue; run_path(g,*o,x,0,P); if(!P.ok) continue; bool above=false; for(int k=0;k<4;k++) if(P.y+CY[*o][k]<0) above=true; if(above) continue;
    Board b=g.b; int c; int l=place(b,P.o,P.x,P.y,c); Move m={(u8)P.o,(i8)P.x,(i8)P.y,(u8)l,(u8)c,(u8)P.n,0,0}; m.S=spawn_after(P.n,P.y,l,g.fc); out.push_back(m); } }
static double mvscore(const Move&m){ return -4.5*(20-m.y)+3.4*m.lines*m.cells; }
static bool apply(GS&g,const Move&m){ int c; place(g.b,m.o,m.x,m.y,c); g.ri=(g.ri+m.S)%32767; g.fc+=m.S; g.cur=g.next; g.next=pick(g.ri,g.cnt,g.id).next; g.held=0; return valid(g.b,g.cur,5,0); }
static bool plan(const GS&g0,std::vector<std::pair<double,Move>>&rank){ std::vector<Move> ms; moves_of(g0,ms); rank.clear(); if(ms.empty()) return false; std::vector<Node> cur,nx; std::vector<Move> first=ms; std::vector<double> best(ms.size(),-1e18);
  for(size_t i=0;i<ms.size();i++){ Node n; n.g=g0; n.acc=mvscore(ms[i]); if(!apply(n.g,ms[i])) continue; n.first=i; n.v=n.acc+eval_board(n.g.b); best[i]=n.v-1e6; cur.push_back(n); }
  for(int d=1;d<D;d++){ nx.clear(); if(cur.size()>(size_t)W){ std::nth_element(cur.begin(),cur.begin()+W,cur.end(),[](const Node&a,const Node&b){return a.v>b.v;}); cur.resize(W); }
    for(auto&c:cur){ moves_of(c.g,ms); for(auto&m:ms){ Node n=c; n.acc+=mvscore(m); if(!apply(n.g,m)) continue; n.v=n.acc+eval_board(n.g.b); if(d==D-1) best[n.first]=std::max(best[n.first],n.v); else nx.push_back(n); } }
    cur.swap(nx); }
  for(size_t i=0;i<first.size();i++) if(best[i]>-1e17) rank.push_back({best[i],first[i]}); std::sort(rank.begin(),rank.end(),[](auto&a,auto&b){return a.first>b.first;}); return !rank.empty(); }
int main(int c,char**v){ if(!load_rom(v[1])) return 1; game_init(); int start=atoi(v[2]); long maxp=atol(v[3]); static Nes n; n.power(0,0);
  auto idle=[&](int k){ while(k--) n.frame_run(0); }; auto press=[&](u8 b){ n.frame_run(b); idle(3); };
  while(n.ram[0xC0]!=1) { press(bStart); } idle(20); printf("title at frame %u rng %02X%02X\n",n.frame,n.ram[0x17],n.ram[0x18]);
  while(n.ram[0xC0]!=2) press(bStart); idle(10); for(int i=0;i<3;i++) press(bD); printf("music type %d (3=off), dmc fetches %u\n",n.ram[0xC2],n.dmcs); while(n.ram[0xC0]!=3) press(bStart); idle(10);
  for(int i=0;i<start%10;i++) press(bR); printf("start level %d\n",n.ram[0x67]); if(start>=10){ n.frame_run(bA); n.frame_run(bA|bStart); n.frame_run(0);} else press(bStart);
  while(n.ram[0xC0]!=4) idle(1); while(n.ram[0xA7]!=2) idle(1); // game running; first piece already up
  printf("game at frame %u level %d cur %d next %d viol %X\n",n.frame,n.ram[0x64],n.ram[0x62],n.ram[0xBF],n.viol); n.viol=0;
  auto t0=std::chrono::steady_clock::now(); long miss=0; std::vector<std::pair<double,Move>> R; u32 f0=n.frame; int maxh=0; u32 lag0=n.lag_n;
  for(long p=0;p<maxp;p++){ GS g=gs_of(n.ram); if(!plan(g,R)){ printf("no move at piece %ld\n",p); break; } Move m=R[0].second; Path P; run_path(g,m.o,m.x,m.delay,P); GS e=g; apply(e,m);
    for(int i=0;i<P.n;i++) n.frame_run(P.in[i]); int k=P.n; static bool dumped=false; int lagb=n.lag_n; while(k<400){ if(!dumped&&c>4&&n.ram[0x64]>=140&&n.ram[0x68]==4&&n.ram[0x72]==4&&!(n.ram[0xB1]&3)){ FILE*f=fopen(v[4],"wb"); fwrite(&n,sizeof n,1,f); fclose(f); dumped=true; } n.frame_run(0); k++; if(n.ram[0x68]==1||n.ram[0x68]==10||n.ram[0x68]==0) break; if(n.viol&~V_LATEOAM) break; }
    GS r=gs_of(n.ram); if(r.lv>=29&&0) printf("x");
    if(n.viol){ printf("piece %ld viol %X at pc %04X level %d lines %02X%02X cleared %d nmi_pc %04X frame %u\n",p,n.viol,n.viol_pc,n.ram[0x64],n.ram[0x71],n.ram[0x70],m.lines,n.lag_pc,n.frame); if(n.viol&~V_LATEOAM) break; n.viol=0; }
    if(!(r.b==e.b)||r.cur!=e.cur||r.next!=e.next||r.ri!=e.ri||k!=m.S){ if(++miss<8) printf("model miss piece %ld: lines %d frames %d vs %d, next %d vs %d board %d lag %d @%04X level %d\n",p,m.lines,k,m.S,r.next,e.next,r.b==e.b,n.lag_n-lagb,n.lag_pc,r.lv); }
    if(n.ram[0x68]!=1){ printf("game over at piece %ld\n",p); break; } int h=0; while(h<20&&!r.b.r[h]) h++; maxh=std::max(maxh,20-h); }
  double s=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
  printf("frame %u (%u in play) level %d lines %02X%02X score %02X%02X%02X maxheight %d misses %ld lagframes %u viol %X  %.1fs\n",n.frame,n.frame-f0,n.ram[0x64],n.ram[0x71],n.ram[0x70],n.ram[0x75],n.ram[0x74],n.ram[0x73],maxh,miss,n.lag_n-lag0,n.viol,s);
  printf("clears 1-4: %02X %02X %02X %02X\n",n.ram[0xD8],n.ram[0xD9],n.ram[0xDA],n.ram[0xDB]); }
