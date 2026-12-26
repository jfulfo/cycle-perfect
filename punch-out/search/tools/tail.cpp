// Plays an input file from power-on in the full emulator, then waits: least pictures to "fight over" over random buttons. usage: tail INPUT [tries [OUT]]
#include "../src/nes.hpp"
#include "../src/boot.hpp"
#include <random>
#include <map>
int main(int c,char**v){ load_rom(ROMFILE); auto in=readf(v[1]); int T=c>2?atoi(v[2]):60; static Nes n,m; n.power(0,0); for(u8 b:in) n.frame_run(b); printf("after picture %zu: mode %d fight %d health %d Mac %d BA %02X clock %d:%d%d.%02d counter %02X\n",in.size(),n.ram[0],n.ram[1],n.ram[0x398],n.ram[0x391],n.ram[0xBA],n.ram[0x302],n.ram[0x304],n.ram[0x305],n.ram[0x306],n.ram[0x1E]); std::mt19937 r(3); std::map<int,int> M; int bi=1<<30; for(int t=0;t<T;t++){ m=n; std::vector<u8> a; int i=1; for(;i<2500;i++){ u8 x=t?(u8)r():0; if((x&3)==3) x&=~3; if((x&12)==12) x&=~12; m.frame_run(x); a.push_back(x); if(m.ram[0]!=1) break; if(i>5&&m.ram[0x398]){ i=-i; break; } } M[i]++; if(i>0&&i<bi&&c>3){ bi=i; std::vector<u8> o=in; o.insert(o.end(),a.begin(),a.end()); FILE*f=fopen(v[3],"wb"); fwrite(o.data(),1,o.size(),f); fclose(f); } } for(auto&q:M) printf(" %d x%d",q.first,q.second); puts(""); }
