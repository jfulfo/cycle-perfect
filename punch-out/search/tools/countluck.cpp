// Which counts go with which get-up health? For all 256 values of the random byte $18 at a knockdown, the real code decides health and count.
// Uses the published run: the picture before each knockdown, buttons varied until the byte takes every value. usage: countluck
#include "../src/sim.hpp"
#include "../src/boot.hpp"
#include <map>
#include <set>
int main(){ load_rom(ROMFILE); Sim::init(); Sim::lean=true; FILE*g=fopen("local/tas/all.ram","rb"); std::vector<u8> a(2050),b(2050); static Nes n; int tot=0; for(long i=0;fread(b.data(),1,2050,g)==2050;i++){ if(a[0]==1&&b[0]==1&&a[0x398]&&!b[0x398]&&b[0x3CA]<2+1){ int k=b[1]; static Sim s; bootfight(n,k); s.from(n); std::map<int,std::map<int,int>> M; int rh=0,rc=0; { FILE*q=fopen("local/tas/all.ram","rb"); std::vector<u8> z(2050); fseek(q,2050*(i+1),SEEK_SET); for(int j=0;j<1300&&fread(z.data(),1,2050,q)==2050;j++) if(z[0x398]){ rh=z[0x398]; rc=j; break; } fclose(q); }
      for(int v=0;v<256;v++){ memcpy(s.ram,a.data(),2048); s.s=a[2048]; s.prg=a[2049]; s.pb=PRG+(s.prg<<13); s.ram[0x19]=v; bool ok=s.frame(0x00); if(!ok||s.ram[0x398]) continue; int j=0; while(!s.ram[0x398]&&j<1300&&s.ram[0]==1){ if(!s.frame(0)) break; j++; } if(s.ram[0]==1) M[s.ram[0x398]][j]++; }
      printf("%-7s picture %ld: published health %d after %d |",OPN[k],i+1,rh,rc); for(auto&h:M){ printf(" health %d:",h.first); for(auto&x:h.second) printf(" %d(%d)",x.first,x.second); printf(" |"); } if(rh&&M.count(rh)){ int d=rc-M[rh].begin()->first; printf(" free gain %d",d); tot+=d; } puts(""); fflush(stdout); } a.swap(b); } printf("free gain in all: %d pictures\n",tot); }
