// Do buttons or luck matter in the first pictures after the bell? The search plays the first 3 without buttons. Here every one of the 2,592 sets of button bytes and every outcome
// of every random decision is played in every picture, and the different memories are counted: (a) all 2 KB except stack, sprites, the button bytes $D0-$DF, scratch $E0-$EF and the
// random numbers $18 $19 $1E, (b) the compared state. "same as the search" = equal to the one state that the search starts from. usage: first3 start.bin pictures      (POKE=file: another bell)
#include "../src/canon.hpp"
#include <set>
#include <map>
#include <string>
static void fix(u8*r){ r[0x398]=r[0x399]=0x40; r[0x391]=r[0x392]=0x60; r[0x323]=1; r[0x324]=5; r[0x321]=r[0x322]=0; r[0x397]=0; r[0x390]=1; if(r[0x347]>8) r[0x347]=0xFF; }
int main(int c,char**v){ load_rom(ROMFILE); Rx::init(); static Nes n; n.power(0,0); bell(n,v[1]); static Rx m,q; m.from(n); q.from(n); u8 l0[1]; for(int i=0;i<3;i++) q.frame(INT[0],l0,0); initkey(q.ram); int N=atoi(v[2]);
  std::vector<std::vector<u8>> W; for(int d=0;d<16;d++) for(int e=0;e<2;e++) for(int A=0;A<3;A++) for(int B=0;B<3;B++) for(int S=0;S<3;S++) for(int L=0;L<3;L++){ u8 z[10]={(u8)d,(u8)(d?(e?0x81:1):(e?1:0)),(u8)(A?0x80:0),(u8)(A==2?0x81:A),(u8)(B?0x40:0),(u8)(B==2?0x81:B),(u8)(S?0x10:0),(u8)(S==2?0x81:S),(u8)(L?0x20:0),(u8)(L==2?0x81:L)}; W.push_back(std::vector<u8>(z,z+10)); }
  auto raw=[&](const u8*r){ std::string s((const char*)r,2048); for(int i=0x100;i<0x300;i++) s[i]=0; for(int i=0xD0;i<0xF0;i++) s[i]=0; for(int i=0x700;i<0x800;i++) s[i]=r[i]; s[0x18]=s[0x19]=s[0x1E]=0; return s; };
  auto red=[&](const u8*r){ static u8 x[2048]; u8 k[MAXK]; memcpy(x,r,2048); fix(x); canon(x); pack(x,k); return std::string((char*)k,KN); };
  struct St{ u8 r[2048]; u8 s; }; std::vector<St> cur(1); memcpy(cur[0].r,m.ram,2048); cur[0].s=m.s; static Rx p; p.from(n); printf("%zu button settings\n",W.size());
  for(int f=1;f<=N;f++){ std::map<std::string,St> nx; std::set<std::string> K; long tried=0,bad=0; int most=0; u8 l[24]; p.frame(INT[0],l,0); for(auto&a:cur) for(auto&w:W){ int nl=0; m.OV=w.data(); while(1){ m.load(a.r); m.s=a.s; bool ok=m.frame(INT[0],l,nl); tried++; int used=m.usedluck; if(used>most) most=used; for(int z=nl;z<used;z++) l[z]=0;
        if(!ok) bad++; else { St b; memcpy(b.r,m.ram,2048); b.s=m.s; nx.emplace(raw(b.r)+(char)b.s,b); K.insert(red(b.r)); } int z=used-1; while(z>=0&&l[z]+1>=m.opt[z]) z--; if(z<0) break; l[z]++; nl=z+1; } }
    bool same=nx.size()==1&&nx.count(raw(p.ram)+(char)p.s)&&K.size()==1&&*K.begin()==red(p.ram); printf("picture %d: %ld plays, %d random decisions at most, stopped %ld; different memories %zu, different compared states %zu%s\n",f,tried,most,bad,nx.size(),K.size(),same?", same as the search":""); fflush(stdout); cur.clear(); for(auto&x:nx) cur.push_back(x.second); if(cur.size()>60) break; } }
