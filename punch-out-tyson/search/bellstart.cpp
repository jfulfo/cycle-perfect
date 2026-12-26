// Every button choice and every luck in the first F running frames after the bell: do all of them lead to the start state of the search?
// usage: bellstart start.bin [F=3] [ctl]   (ctl: control, one byte of Mac's action changed before the last frame in the no-button line; must be seen)
#include "../src/canon.hpp"
#include <set>
#include <map>
static void fix(u8*r){ r[0x398]=r[0x399]=0x40; r[0x391]=r[0x392]=0x60; r[0x323]=1; r[0x324]=5; r[0x321]=r[0x322]=0; r[0x397]=0; r[0x390]=1; if(r[0x347]>8) r[0x347]=0xFF; }
int main(int c,char**v){ load_rom(ROMFILE); Rx::init(); static Nes n; n.power(0,0); bell(n,v[1]); int F=c>2?atoi(v[2]):3; static Rx m0; m0.from(n); static Rx s0; s0.from(n); u8 l0[1]; for(int i=0;i<F;i++) m0.frame(INT[0],l0,0); initkey(m0.ram); static u8 cc[2048];
  auto key=[&](const u8*r){ memcpy(cc,r,2048); fix(cc); canon(cc); std::string k(KN,0); pack(cc,(u8*)&k[0]); return k; }; std::string st=key(m0.ram);
  if(c>3){ static u8 x[2048]; memcpy(x,m0.ram,2048); x[0x50]^=1; printf("control: %s\n",key(x)==st?"NOT SEEN":"seen"); }
  struct S{ std::string r; std::string how; }; std::map<std::string,std::string> cur; cur[std::string((char*)s0.ram,2048)]=""; u8 sp=s0.s; static Rx m; m.from(n); long bad=0,tot=0; std::map<int,long> tc;
  for(int f=0;f<F;f++){ std::map<std::string,std::string> nx; std::set<std::string> ks; for(auto&q:cur) for(int ii=0;ii<NINT;ii++){ u8 lk[24]; int nl=0; while(1){ m.load((const u8*)q.first.data()); m.s=sp; bool ok=m.frame(INT[ii],lk,nl); int used=m.usedluck; for(int z=nl;z<used;z++) lk[z]=0; tot++; tc[m.touched]++; if(!ok||m.ram[0]!=1) bad++; else { nx.emplace(std::string((char*)m.ram,2048),q.second+" "+std::to_string(ii)); ks.insert(key(m.ram)); } int z=used-1; while(z>=0&&lk[z]+1>=m.opt[z]) z--; if(z<0) break; lk[z]++; nl=z+1; } } cur.swap(nx); printf("frame %d: raw states %zu, normalised %zu\n",f+1,cur.size(),ks.size()); }
  printf("pictures %ld, not possible %ld; buttons read in: ",tot,bad); for(auto&x:tc) printf("%d:%ld ",x.first,x.second); puts("");
  std::map<std::string,std::pair<int,std::string>> g; for(auto&q:cur){ auto&e=g[key((const u8*)q.first.data())]; if(!e.first++) e.second=q.second; } printf("different start states %zu, the search's start %s\n",g.size(),g.count(st)?"is among them":"IS MISSING");
  int o=0; for(auto&e:g){ if(e.first==st) continue; if(++o>25) break; printf("  %d x, buttons%s:",e.second.first,e.second.second.c_str()); for(int i=0;i<KN;i++) if(e.first[i]!=st[i]) printf(" %03X %02X/%02X",KEY[i],(u8)st[i],(u8)e.first[i]); puts(""); } }
