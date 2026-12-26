// From the last knockdown to the next bell with the published presses, moved a little: all by the same amount first, then one by one. usage: menus INPUT OUT button@pictures ... (button hex, two pictures each; pictures counted from the end of INPUT)
#include "../src/nes.hpp"
#include "../src/boot.hpp"
#include <algorithm>
int main(int c,char**v){ load_rom(ROMFILE); auto in=readf(v[1]); std::vector<u8> X; std::vector<int> D; for(int i=3;i<c;i++){ unsigned x; int d; sscanf(v[i],"%x@%d",&x,&d); X.push_back(x); D.push_back(d); }
  static Nes n,base; base.power(0,0); for(u8 x:in) base.frame_run(x); int best=1<<30; auto B=D;
  auto run=[&](const std::vector<int>&d){ n=base; bool left=false; for(int i=1;i<=std::min(6000,best);i++){ u8 x=0; for(size_t j=0;j<d.size();j++) if(i==d[j]||i==d[j]+1) x=X[j]; u8 p=n.ram[0x300]; n.frame_run(x); if(n.ram[0]!=1) left=true; if(left&&bellnow(n)&&!p) return i; } return 1<<30; };
  auto go=[&](std::vector<int> d){ int r=run(d); if(r<best){ best=r; B=d; printf("bell after %d pictures (picture %zu), fight %d Mac %d, presses",r,in.size()+r,n.ram[1],n.ram[0x391]); for(int z:d) printf(" +%d",z); puts(""); fflush(stdout); } };
  for(int e=-3;e<=25;e++){ auto d=D; for(int&z:d) z+=e; go(d); } for(size_t j=0;j<D.size();j++) for(int e=-8;e<=8;e++){ auto d=B; for(size_t k=j;k<d.size();k++) d[k]+=e; go(d); }
  if(best<1<<29){ in.resize(in.size()+best,0); size_t S=in.size()-best; for(size_t j=0;j<B.size();j++) for(int z=0;z<2;z++) in[S+B[j]-1+z]=X[j]; FILE*f=fopen(v[2],"wb"); fwrite(in.data(),1,in.size(),f); fclose(f); } }
