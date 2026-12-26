// How long does a fight take to end when the opponent stays down? One picture before the hit $BA is set to FF by hand (program: he does not get up, $B30A). Only for the length of the count; the state is not a real one.
// usage: stay INPUT PICTURE(of a knockdown) [tries]   prints the pictures to "fight over" for every shift of the picture counter $1E, least over random buttons
#include "../src/nes.hpp"
#include "../src/boot.hpp"
#include <random>
#include <map>
int main(int c,char**v){ load_rom(ROMFILE); auto in=readf(v[1]); long P=atol(v[2]); int T=c>3?atoi(v[3]):30; static Nes n,l,m; n.power(0,0); for(long i=0;i<P-1;i++) n.frame_run(in[i]); l=n; std::mt19937 r(1); printf("fight %d health %d\n",l.ram[1],l.ram[0x398]);
  for(int d=0;d<16;d++){ std::map<int,int> M; for(int t=0;t<T;t++){ m=l; m.ram[0xBA]=0xFF; m.ram[0x1E]-=d; int i=1; bool up=false; for(;i<2500;i++){ u8 x=i==1?in[P-1]:t?(u8)r():0; if((x&3)==3) x&=~3; if((x&12)==12) x&=~12; m.frame_run(x); if(m.ram[0]!=1) break; if(i>5&&m.ram[0x398]){ up=true; break; } } M[up?-i:i]++; } printf("counter -%d:",d); int k=0; for(auto&q:M) if(k++<4) printf(" %d x%d",q.first,q.second); puts(""); fflush(stdout); } }
