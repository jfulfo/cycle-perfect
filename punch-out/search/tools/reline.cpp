// Moves a line (tools/bfs.cpp LINE=) to another start state: plays its buttons and its luck from there and writes the new states. usage: reline FILE.ram PICTURE LINE OUT
#include <map>
#include "../src/relax.hpp"
#include "../src/boot.hpp"
#include "../src/canon.hpp"
int main(int c,char**v){ load_rom(ROMFILE); Rx::init(); static u8 z[2050]; FILE*g=fopen(v[1],"rb"); fseek(g,2050L*(atol(v[2])-1),SEEK_SET); if(fread(z,1,2050,g)!=2050) return 1; fclose(g); static Nes n; n.power(0,0); memcpy(n.ram,z,2048); n.s=z[2048]; n.prg=z[2049]; auto ln=readf(v[3]); initkey(n.ram); size_t R=12+KN+6; int L=ln.size()/R; static u8 b[2048]; memcpy(b,n.ram,2048); canon(b); static Rx m; m.from(n); std::map<int,int> D; int first=-1,bad=0;
  for(int l=0;l<L;l++){ u8*r=&ln[l*R]; m.load(b); m.s=n.s; m.prg=n.prg; m.pb=PRG+(m.prg<<13); u8 lk[24]={0}; memcpy(lk,r+2,10); bool ok=m.frame(INT[r[0]],lk,r[1]); if(!ok||m.usedluck!=r[1]) bad++; memcpy(b,m.ram,2048); canon(b); for(int i=0;i<KN;i++) if(b[KEY[i]]!=r[12+i]){ D[KEY[i]]++; if(first<0) first=l; } for(int i=0;i<KN;i++) r[12+i]=b[KEY[i]]; memcpy(r+12+KN,b+0x302,6); }
  FILE*f=fopen(v[4],"wb"); fwrite(ln.data(),1,ln.size(),f); fclose(f); printf("%d pictures, %d with other luck use, first other state %d; end: health %d stars %d hearts %d%d\n",L,bad,first,b[0x398],b[0x342],b[0x323],b[0x324]); for(auto&x:D) printf("%03X:%d ",x.first,x.second); puts(""); }
