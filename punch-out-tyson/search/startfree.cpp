// Which memory cells of the bell can matter? All 2,048 cells count as unknown at the bell. All buttons and all luck, picture by picture (plain core of the relaxed model, reads and
// writes watched); a state is the reduced state plus the set of cells not yet rewritten. A read of a cell that is still unknown is reported with the place in the program; such a cell
// matters, or must have the same value at every bell. Cells never reported within F pictures cannot change anything in them, whatever their values.
// The hooks: buttons ($D0,$D2-$DB) and luck are free in the model, so nothing old is read there. usage: startfree start.bin F maxstates [cell(hex) treated as rewritten]...
#define RXTRACE
#include "../src/canon.hpp"
#include <bitset>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
typedef std::bitset<2048> M; static M cur; static bool on=false; static std::map<int,std::map<int,std::pair<long,int>>> REP; static int FR=0;
static void rh(u16 a,u16 pc){ a&=0x7FF; if(on&&cur[a]){ auto&e=REP[a][pc]; if(!e.first++) e.second=FR; } }
static void wh(u16 a){ if(on) cur[a&0x7FF]=0; }
static void fix(u8*r){ r[0x398]=r[0x399]=0x40; r[0x391]=r[0x392]=0x60; r[0x323]=1; r[0x324]=5; r[0x321]=r[0x322]=0; r[0x397]=0; r[0x390]=1; if(r[0x347]>8) r[0x347]=0xFF; }
int main(int c,char**v){ load_rom(ROMFILE); Rx::init(); static Nes n; n.power(0,0); bell(n,v[1]); static Rx m; m.from(n); m.plain=true; RH=0; WH=0; int F=atoi(v[2]); size_t mx=atol(v[3]); u8 sp=m.s; static Rx t; t.from(n); u8 l0[1]; for(int i=0;i<3;i++) t.frame(INT[0],l0,0); initkey(t.ram);
  if(getenv("WALK")){ // random play with random luck through hits and counts: cells read while unknown at any time of the fight (a test, not complete)
    int N=atoi(getenv("WALK")); M al; al.set(); for(int i=0xD0;i<=0xDB;i++) if(i!=0xD1) al[i]=0; for(int i=4;i<c;i++) al[strtol(v[i],0,16)]=0; u32 r=12345; auto rnd=[&]{ r^=r<<13; r^=r>>17; r^=r<<5; return r; }; long pics=0; int hits=0,kt=0,km=0; RH=rh; WH=wh; std::map<int,int> acts;
    for(int w=0;w<N;w++){ m.load(n.ram); m.s=sp; cur=al; int hold=0,ii=0; for(FR=1;FR<=F;FR++){ u8 lk[24]; for(auto&x:lk) x=rnd()%8; if(hold--<=0){ ii=rnd()%3?rnd()%NINTC:0; hold=rnd()%6; } u8 l2[24]; for(int z=0;z<24;z++) l2[z]=lk[z]&1; int h0=m.ram[0x398],g0=m.ram[0x391]; if(w%3) m.ram[0x391]=m.ram[0x391]?std::max<int>(m.ram[0x391],w%3==1?0x60:1):0; on=true; bool ok=m.frame(INT[ii],w&1?l2:lk,24); on=false; if(!ok||m.ram[0]!=1) break; pics++; acts[m.ram[0x90]&0x7F]++; if(m.ram[0x398]<h0){ hits++; if(!m.ram[0x398]) kt++; } if(!m.ram[0x391]&&g0) km++; } }
    printf("walks %d, pictures %ld, hits %d, knockdowns of Tyson %d, of Mac %d, actions of Tyson:",N,pics,hits,kt,km); for(auto&x:acts) printf(" %02X",x.first); puts("\nread while unknown (cell, first picture, place):"); for(auto&a:REP){ auto&p=*a.second.begin(); printf(" %03X %d %04X;",a.first,p.second.second,p.first); } puts(""); return 0; }
  std::vector<M> ms; std::map<std::string,int> mi; auto id=[&](const M&x){ std::string q=x.to_string(); auto i=mi.find(q); if(i!=mi.end()) return i->second; ms.push_back(x); mi[q]=ms.size()-1; return (int)ms.size()-1; }; M all; all.set(); for(int i=0xD0;i<=0xDB;i++) if(i!=0xD1) all[i]=0; for(int i=4;i<c;i++) all[strtol(v[i],0,16)]=0;
  struct S{ std::string r; int m; }; std::vector<S> A,B; A.push_back({std::string((char*)n.ram,2048),id(all)}); RH=rh; WH=wh; long tot=0; M never=all; bool capped=false;
  for(FR=1;FR<=F&&!A.empty();FR++){ B.clear(); std::unordered_set<std::string> seen; for(auto&q:A){ int NI=1; for(int ii=0;ii<NI;ii++){ u8 lk[24]; int nl=0; while(1){ m.load((const u8*)q.r.data()); m.s=sp; cur=ms[q.m]; on=true; bool ok=m.frame(INT[ii],lk,nl); on=false; tot++; if(m.touched) NI=NINT; int used=m.usedluck; for(int z=nl;z<used;z++) lk[z]=0;
        if(ok&&m.ram[0]==1&&m.ram[0x398]&&m.ram[0x391]){ static u8 x[2048]; memcpy(x,m.ram,2048); fix(x); canon(x); u8 k[MAXK]; pack(x,k); for(int z=0;z<2048;z++) if(cur[z]) never[z]=never[z]; int mm=id(cur); std::string h((char*)k,KN); h.append((char*)&mm,4); if(seen.insert(h).second){ if(B.size()<mx) B.push_back({std::string((char*)m.ram,2048),mm}); else capped=true; } }
        int z=used-1; while(z>=0&&lk[z]+1>=m.opt[z]) z--; if(z<0) break; lk[z]++; nl=z+1; } } } A.swap(B); if(FR%20==0||FR<4){ M u; for(auto&q:A) u|=ms[q.m]; printf("picture %d: %zu states, %zu sets, still unknown somewhere %zu, cells reported %zu%s\n",FR,A.size(),ms.size(),u.count(),REP.size(),capped?" (cut)":""); fflush(stdout); } }
  M u; for(auto&q:A) u|=ms[q.m]; printf("pictures run %ld; read while unknown:\n",tot); for(auto&a:REP){ printf(" $%03X = %02X:",a.first,n.ram[a.first]); int j=0; for(auto&p:a.second) if(j++<4) printf(" at $%04X (first picture %d, %ldx)",p.first,p.second.second,p.second.first); puts(""); }
  printf("still unknown at the end:"); for(int i=0;i<2048;i++) if(u[i]&&(i<0x200||i>=0x300)) printf(" %03X",i); puts(""); }
