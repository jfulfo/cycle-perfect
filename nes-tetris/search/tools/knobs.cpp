// For each point of the 281,600-line counter cycle and each kind of clear: what happens in the scoring frame?
// A template state (taken from real play, one frame before scoring) gets the counters written in; the emulator does the rest.
#include "game.hpp"
typedef int64_t i64;
#include <set>
#include <map>
#include <thread>
#include <mutex>
#include <string>
struct LS { u8 lo,hi,lv; bool operator<(const LS&o)const{ return memcmp(this,&o,3)<0; } };
static LS stepl(LS s){ s.lo++; if((s.lo&15)>=10){ s.lo+=6; if(s.lo>=0xA0){ s.lo&=15; s.hi++; } } if(!(s.lo&15)){ u8 G=(s.hi<<4)|(s.lo>>4); if((u8)(s.lv-G)&0x80) s.lv++; } return s; }
static Nes T;
struct Out { u8 bad; u16 pc; u8 lag; };
// d: phase of the main loop against the picture (0..5), par: DMA alignment, carry: tens digit of the clear counter rolls over
static int HD=0,BOX=0; // legal controls: drop points held at landing; next-piece box hidden
static Out trial(LS s,int k,int d,int par,int carry,int nudge){ Nes n=T; n.cyc+=par; n.fs+=3*(par+d); n.mlast=0; n.evk=1; n.set_ev();
  u8*m=n.ram; m[0x64]=s.lv; m[0x70]=s.lo; m[0x71]=s.hi; m[0x73]=m[0x74]=m[0x75]=0x99; m[0x76]=k; m[0x6F]=HD; m[0xDF]=BOX; for(int i=0;i<4;i++) m[0x6A+i]=i<k?16+i:0; for(int i=0;i<4;i++) m[0xD8+i]=carry?0x09:0x03; n.viol=0; n.lag_n=0;
  LS e=s; for(int i=0;i<k;i++) e=stepl(e); u8 pf[200]; memcpy(pf,m+0x400,200); u8 st[14]; memcpy(st,m+0x3F0,14); u8 cur=m[0xBF]; u16 firstlag=0; int lag=0;
  for(int i=0;i<12;i++){ u32 l0=n.lag_n; n.frame_run(0); if(!i&&nudge){ n.fs+=3*(i64)nudge; n.set_ev(); } if(n.lag_n!=l0){ lag+=n.lag_n-l0; firstlag=n.lag_pc; } if(n.viol&~V_LATEOAM) return {1,n.lag_pc,(u8)lag}; if(m[0x68]==1) break; }
  bool ok=m[0x68]==1&&m[0x64]==e.lv&&m[0x70]==e.lo&&m[0x71]==e.hi&&m[0x73]==0x99&&m[0x74]==0x99&&m[0x75]==0x99&&!memcmp(pf,m+0x400,200)&&m[0x62]==cur&&m[0xC0]==4&&m[0xBD]==3&&!memcmp(st,m+0x3F0,1);
  return {(u8)(ok?0:2),firstlag,(u8)lag}; }
int main(int c,char**v){ if(!load_rom(v[1])) return 1; game_init(); FILE*f=fopen(v[2],"rb"); if(!f||fread(&T,sizeof T,1,f)!=1) return 1; fclose(f);
  int l0=atoi(v[3]),l1=atoi(v[4]); LS s={0,0,18}; std::set<LS> all; for(int i=0;i<563200;i++){ if(i>=281600&&s.lv>=l0&&s.lv<=l1) all.insert({s.lo,(u8)(s.hi&15),s.lv}); s=stepl(s); } std::vector<LS> L(all.begin(),all.end());
  std::vector<int> hs={0,2,3,4,5,6,7,8}; int b0=0,b1=2; if(c>6){ hs={0,3}; b0=1; } for(int b=b0;b<b1;b++) for(int h:hs){ BOX=b; HD=h; std::vector<std::array<u8,4>> g(L.size()); std::atomic<size_t> nx{0}; std::vector<std::thread> th;
    for(int t=0;t<5;t++) th.emplace_back([&]{ for(size_t i;(i=nx++)<L.size();) for(int k=1;k<=4;k++){ int gd=0; bool near=L[i].lv>=140&&L[i].lv<=200; for(int d=0;d<6;d++){ bool ok=true; for(int z=near?-12:0;z<=(near?12:0)&&ok;z+=3) ok=!trial(L[i],k,d,0,0,z).bad; gd+=ok; } g[i][k-1]=gd; } }); for(auto&t:th) t.join();
    FILE*o=fopen((std::string(v[5])+"_b"+std::to_string(b)+"_h"+std::to_string(h)+".bin").c_str(),"wb"); for(size_t i=0;i<L.size();i++){ u8 r[8]={L[i].lo,L[i].hi,L[i].lv,0,g[i][0],g[i][1],g[i][2],g[i][3]}; fwrite(r,1,8,o); } fclose(o); } }
