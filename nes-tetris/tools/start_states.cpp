// EVERY power-on position AND every RAM content without the warm-start mark, in two steps, as the Lean check does it.
// Step 1: 89,342 dots x 2 parities x 2 flags, one picture. The game has not read any RAM yet (checked: RAM reads are counted), so RAM does not matter.
// Step 2: each state left x the place (0..4) of the first byte that differs from the mark x its 255 values, up to picture H, no button pressed.
// Only $755-$7FF may keep what they held; they are left out of the comparison. usage: allkinds ROM H RULE PART PARTS OUT   OUT: hash of the state, cases, dot, parity, flag, place; OUT.tab1: dot, parity, flag
#define COLDCHECK
static long COLD[2048]; static bool WR[2048]; // RAM bytes read before anything was written there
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

struct E{ long cnt,first; };
static const u8 W[5]={0x12,0x34,0x56,0x78,0x9A};
static void fill(Nes&m,int k,int x){ memset(m.ram,x*7+k,2048); for(int i=0;i<k;i++) m.ram[0x750+i]=W[i]; m.ram[0x750+k]=x; }
int main(int c,char**v){ load_rom(v[1]); int H=atoi(v[2]); Nes::brq=atoi(v[3]); int pi=atoi(v[4]),pn=atoi(v[5]); static Nes n,m; std::unordered_map<std::string,E> A; struct G{ Nes*s; long id; }; std::vector<G> L; long direct=0,kept=0;
  for(int par=0;par<2;par++){ Nes::parx=par; for(int vb=0;vb<2;vb++) for(long p=0;p<DOTS*LINES;p++){ long id=p*4+par*2+vb; memset(COLD,0,sizeof COLD); memset(WR,0,sizeof WR); at(n,p,vb); n.frame_run(0); bool used=false; for(int i=0;i<2048;i++) if(COLD[i]||WR[i]){ used=true; break; }
    if(used){ direct++; L.push_back({0,id}); continue; } kept++; auto&e=A[key(n)]; if(!e.cnt++){ e.first=id; L.push_back({new Nes(n),id}); } } }
  printf("after 1 picture: %ld starts have not used RAM and are in %zu different states; %ld starts have used RAM and are played case by case from power-on\n",kept,A.size(),direct); fflush(stdout);
  { FILE*o=fopen((std::string(v[6])+".tab1").c_str(),"w"); for(auto&l:L) if(l.s) fprintf(o,"%ld %ld %ld\n",l.id/4,l.id/2%2,l.id%2); fclose(o); } // first table: one start for each state after 1 picture in which no RAM was used
  std::unordered_map<std::string,E> U; std::unordered_map<std::string,long> B[5]; long val=0,bad=0,done=0; long li=0; for(auto&l:L){ if(li++%pn!=pi) continue; int par=l.id/2%2; Nes::parx=par; for(int k=0;k<5;k++){ std::string k0; for(int x=0;x<256;x++){ if(x==W[k]) continue; if(l.s) m=*l.s; else at(m,l.id/4,l.id%2); fill(m,k,x); for(int h=l.s?1:0;h<H;h++){ m.frame_run(0); if(m.viol&~V_LATEOAM) bad++; } memset(m.ram+0x755,0,0xAB); std::string s=key(m); if(k0.empty()) k0=s; else if(k0!=s) val++; B[k][s]++; auto&e=U[s]; if(!e.cnt++) e.first=l.id*8+k; } } if(++done%100==0){ printf("%ld of %zu, %zu states\n",done,L.size(),U.size()); fflush(stdout); } }
  printf("after %d pictures: %zu different states in all; by place of the first difference: %zu %zu %zu %zu %zu; cases where the value matters %ld; bad events %ld\n",H,U.size(),B[0].size(),B[1].size(),B[2].size(),B[3].size(),B[4].size(),val,bad); FILE*o=fopen(v[6],"w"); if(o) for(auto&e:U){ long s=e.second.first/8; u64 h=14695981039346656037ull; for(unsigned char ch:e.first) h=(h^ch)*1099511628211ull; fprintf(o,"%016llx %ld %ld %ld %ld %ld\n",(unsigned long long)h,e.second.cnt,s/4,s/2%2,s%2,e.second.first%8); } }
