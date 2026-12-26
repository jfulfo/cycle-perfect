// Honda II's rush knockout, earliest: many random ways up to 0:58, then random continuations; keeps those in which $BA becomes FF first; then tries body punches into the window.
// usage: rushko2 INPUT PICTURE(start) WIDTH SEED OUT      real buttons, real luck
#include "../src/sim.hpp"
#include "../src/boot.hpp"
#include <random>
#include <algorithm>
#include <map>
struct W{ u8 r[2048]; std::vector<u8> in; int t; };
int main(int c,char**v){ load_rom(ROMFILE); Sim::init(); Sim::lean=false; auto in=readf(v[1]); long P=atol(v[2]); size_t N=atol(v[3]); std::mt19937 r(atoi(v[4])); static Nes n; n.power(0,0); for(long i=0;i<P;i++) n.frame_run(in[i]); static Sim s0,s; s0.from(n); std::vector<W> cur(1); memcpy(cur[0].r,s0.ram,2048);
  auto put=[&](const u8*w){ s=s0; memcpy(s.ram,w,2048); s.s=s0.s; s.prg=s0.prg; s.pb=PRG+(s.prg<<13); s.jam=0; };
  auto sec=[&](const u8*q){ return q[0x302]*60+q[0x304]*10+q[0x305]; };
  struct Pad{ int hold=0; u8 b=0; u8 next(std::mt19937&r,int punch){ if(hold--<=0){ int k=r()%16; b= k<2?1:k<4?2:k<6?4:k<6+punch?((r()&1?0x80:0x40)|(r()&1?8:0)):0; hold=b?3:r()%14; } return b; } };
  while(sec(cur[0].r)<57){ std::vector<W> nx; int tries=std::max<int>(3,(int)(N*3/cur.size())); for(auto&w:cur) for(int t=0;t<tries;t++){ put(w.r); W z; z.in=w.in; bool ok=true; Pad p; int pu=t%3; for(int i=0;i<60&&ok;i++){ u8 b=p.next(r,pu); ok=s.frame(b); z.in.push_back(b); if(!ok||s.ram[0]!=1||s.ram[0x391]<20||!s.ram[0x398]) ok=false; } if(!ok) continue; memcpy(z.r,s.ram,2048); nx.push_back(z); } if(nx.empty()){ puts("all lost"); return 1; } std::shuffle(nx.begin(),nx.end(),r); if(nx.size()>N) nx.resize(N); cur.swap(nx); }
  printf("%zu ways at 0:%d after %zu pictures\n",cur.size(),sec(cur[0].r),cur[0].in.size()); fflush(stdout);
  std::vector<W> op; std::map<int,int> H; for(auto&w:cur) for(int t=0;t<40;t++){ put(w.r); std::vector<u8> a=w.in; Pad p; int pu=t%5; for(int i=0;i<420;i++){ u8 b=p.next(r,pu); if(!s.frame(b)) break; a.push_back(b); if(s.ram[0]!=1||!s.ram[0x391]||!s.ram[0x398]) break; if(s.ram[0xBA]==0xFF){ H[a.size()]++; W z; z.in=a; z.t=a.size(); op.push_back(z); break; } } }
  printf("window opens at (picture: ways):"); int k=0; for(auto&h:H) if(k++<14) printf(" %ld:%d",P+h.first,h.second); puts(""); fflush(stdout);
  std::stable_sort(op.begin(),op.end(),[](const W&a,const W&b){ return a.t<b.t; }); if(op.size()>150) op.resize(150); int best=1<<30;
  for(auto&w:op){ if(w.t>=best) break; /* the state 40 pictures before the window, then a punch */ int q=w.t-40; put(s0.ram); for(int i=0;i<q;i++) s.frame(w.in[i]); static u8 m[2048]; memcpy(m,s.ram,2048); for(int t=0;t<600;t++){ put(m); std::vector<u8> a(w.in.begin(),w.in.begin()+q); int pt=r()%40,cut=r()%40; u8 pb=(r()&1)?0x80:0x40; for(int i=0;i<60;i++){ u8 b= i>=pt&&i<pt+3?pb: i<cut&&i<pt-6?w.in[q+i]:0; if(!s.frame(b)) break; a.push_back(b); if(s.ram[0]!=1||!s.ram[0x391]) break; if(!s.ram[0x398]){ if((int)a.size()<best){ best=a.size(); std::vector<u8> o(in.begin(),in.begin()+P); o.insert(o.end(),a.begin(),a.end()); FILE*f=fopen(v[5],"wb"); fwrite(o.data(),1,o.size(),f); fclose(f); printf("hit at picture %ld (window from %ld), clock %d:%d%d, Mac %d, counter %02X\n",P+(long)a.size(),P+(long)w.t,s.ram[0x302],s.ram[0x304],s.ram[0x305],s.ram[0x391],s.ram[0x1E]); fflush(stdout); } break; } } } } }
