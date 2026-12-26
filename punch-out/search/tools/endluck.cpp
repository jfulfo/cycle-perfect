// Last knockdown of each fight -> fight over: how many pictures, over random buttons after it (a) and over other random bytes $18/$19 set by hand one picture before it (b: only a hint, not reachable by itself).
// usage: endluck INPUT [tries]
#include "../src/nes.hpp"
#include "../src/boot.hpp"
#include <map>
#include <random>
int main(int c,char**v){ load_rom(ROMFILE); auto in=readf(v[1]); int T=c>2?atoi(v[2]):60; static Nes n,b,l; n.power(0,0); std::mt19937 r(1); bool have=false; long lp=0;
  auto over=[&](Nes&m,bool rnd,u8 first){ for(int i=1;i<2000;i++){ u8 x=i==1?first:rnd?(u8)r():0; if((x&3)==3) x&=~3; if((x&12)==12) x&=~12; m.frame_run(x); if(m.ram[0]!=1) return i; } return -1; };
  for(long i=0;i<=(long)in.size()+800;i++){ b=n; u8 h=n.ram[0x398],g=n.ram[0]; u8 x=i<(long)in.size()?in[i]:0; n.frame_run(x); if(n.ram[0]==1&&g==1&&h&&!n.ram[0x398]){ l=b; lp=i; have=true; } if(have&&g==1&&n.ram[0]!=1){ static Nes m; std::map<int,int> A,B; u8 fx=lp<(long)in.size()?in[lp]:0; for(int t=0;t<T;t++){ m=l; A[over(m,true,fx)]++; m=l; m.ram[0x19]=r(); m.ram[0x18]=r(); B[over(m,false,fx)]++; } printf("fight %2d last down %ld, over after %ld | random buttons:",l.ram[1],lp+1,i-lp+1); for(auto&q:A) printf(" %d x%d",q.first,q.second); printf(" | other random byte:"); for(auto&q:B) printf(" %d x%d",q.first,q.second); puts(""); fflush(stdout); have=false; } } }
