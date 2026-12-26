// After the last hit of a fight: does the time until the fight is over depend on what is pressed? Plays INPUT up to picture P (last hit), then the film's own presses, nothing, or N random patterns; prints when mode $00 leaves 1. usage: afterhit INPUT N P...
#include "../src/nes.hpp"
#include "../src/boot.hpp"
#include <random>
#include <map>
#include <thread>
#include <mutex>
int main(int c,char**v){ load_rom(ROMFILE); auto in=readf(v[1]); int N=atoi(v[2]);
  static Nes n; n.power(0,0); int at=0; for(int a=3;a<c;a++){ int P=atoi(v[a]); for(;at<P;at++) n.frame_run(in[at]); static Nes s; s=n; int SH=getenv("SHIFT")?atoi(getenv("SHIFT")):0; s.ram[0x1E]-=SH; /* SHIFT=d: as if the last hit came d pictures earlier (picture counter $1E set by hand) */
    auto run=[&](int kind,unsigned seed){ Nes*m=new Nes(s); std::mt19937 g(seed); int dens=g()%4; int r=0; for(int i=0;i<2500;i++){ u8 x=0; if(kind==1) x=P+i<(int)in.size()?in[P+i]:0; if(kind==2&&(dens==0||g()%(1<<dens)==0)){ x=g()&0xEF; if((x&3)==3) x&=~3; if((x&12)==12) x&=~12; } m->frame_run(x); if(m->ram[0]!=1){ r=i+1; break; } } delete m; return r; };
    std::map<int,int> H; std::mutex mu; std::vector<std::thread> t; for(int q=0;q<2;q++) t.emplace_back([&,q]{ for(int k=q;k<N;k+=2){ int r=run(2,k+1); std::lock_guard<std::mutex> l(mu); H[r]++; } }); for(auto&x:t) x.join();
    printf("last hit %d: film %d, nothing pressed %d, random:",P,run(1,0),run(0,0)); int z=0; for(auto&x:H) if(z++<8) printf(" %d:%d",x.first,x.second); printf(" (%zu values)\n",H.size()); fflush(stdout); } }
