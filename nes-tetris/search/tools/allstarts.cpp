// EVERY power-on position: 89,342 dots x 2 parities x blank flag down/up, no button pressed for H pictures. How many different complete states are left?
// usage: allstarts ROM H [OUT]    OUT: one line per state: number of starts, first start (dot parity flag)
#include "nes.hpp"
#include "flat.hpp"
#include <unordered_map>
#include <map>
#include <algorithm>
static void at(Nes&n,long p,int vbl){ n.power(0,0); n.cyc+=90000; n.mlast=NEVER-5; n.fs=3*n.cyc-p; static const long e[4]={240*341,241*341+1,261*341+1,261*341+339}; int k=0; while(k<4&&e[k]<=p) k++; if(k==4){ n.fs+=DOTS*LINES; k=0; } n.evk=k; n.vbl=vbl; n.boundary=0; n.set_ev(); }
// the state without names, for speed: everything that flat() holds, parity as the program can notice it
static std::string key(const Nes&n){ std::string s; auto put=[&](const void*p,size_t k){ s.append((const char*)p,k); };
#define P(f) put(&n.f,sizeof n.f)
  P(ram);P(vram);P(pal);P(oam);P(ctrl);P(mask);P(vbl);P(oamaddr);P(fx);P(w);P(rbuf);P(ppudb);P(v);P(t);P(odd);P(mctl);P(mchr0);P(mchr1);P(mprg);P(msh);P(mcnt);P(strobe);P(sh1);P(sh2);P(pad);P(apu);P(dmc_on);P(dmc_left);P(a);P(x);P(y);P(s);P(p);P(pc);P(evk);
  long long rel=(long long)(n.fs-3*n.cyc); put(&rel,8); u8 par=(n.cyc^Nes::parx)&1; put(&par,1); u8 np=n.nmi_at!=NEVER; put(&np,1); return s; }
int main(int c,char**v){ load_rom(v[1]); Nes::brq=0; int H=atoi(v[2]); static Nes n; struct E{ long cnt,first; }; std::vector<std::unordered_map<std::string,E>> M(H+1); long bad=0;
  for(int par=0;par<2;par++){ Nes::parx=par; for(int vb=0;vb<2;vb++) for(long p=0;p<DOTS*LINES;p++){ at(n,p,vb); for(int h=1;h<=H;h++){ n.frame_run(0); if(n.viol&~V_LATEOAM) bad++; if(h<H-3) continue; auto&e=M[h][key(n)]; if(!e.cnt++) e.first=p*4+par*2+vb; } } }
  printf("%ld starts; bad events %ld\n",(long)(DOTS*LINES)*4,bad); for(int h=std::max(1,H-3);h<=H;h++) printf("after %d pictures: %zu different complete states\n",h,M[h].size()); std::vector<std::pair<long,long>> w; for(auto&e:M[H]) w.push_back({-e.second.cnt,e.second.first}); std::sort(w.begin(),w.end()); FILE*o=c>3?fopen(v[3],"w"):0; for(size_t i=0;i<w.size();i++){ long s=w[i].second; if(o) fprintf(o,"%ld %ld %ld %ld\n",-w[i].first,s/4,s/2%2,s%2); if(i<5||i+5>=w.size()) printf("  %ld starts, first: dot %ld parity %ld flag %ld\n",-w[i].first,s/4,s/2%2,s%2); } }
