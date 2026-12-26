// Each rule of canon() on each fight: two copies of a random state, one with the rule applied once, then equal buttons and luck for 300 frames:
// health, clock, actions and decisions must stay equal. usage: canonall tests seed [wrong] [lo hi]   wrong=1: control, another byte is changed as well
#include "../src/canon.hpp"
#include "../src/boot.hpp"
#include <random>
#include <map>
int main(int c,char**v){ load_rom(ROMFILE); Rx::init(); int N=atoi(v[1]),wrong=c>3?atoi(v[3]):0,lo=c>4?atoi(v[4]):0,hi=c>5?atoi(v[5]):13; static Nes n; static Rx m,t; mkkey(); KN=KEY.size();
  for(int k=lo;k<=hi;k++){ bootfight(n,k); m.from(n); t.from(n); static u8 s0[2048]; memcpy(s0,m.ram,2048); u8 sp=m.s; std::mt19937 r(atoi(v[2])*100+k); printf("%2d %-7s",k,OPN[k]);
    for(int rule=1;rule<4096;rule<<=1){ if(rule==2) continue; long tests=0,fail=0,tries=0; std::map<int,int> wh; m.load(s0); m.s=sp; int hold=0,h=0; while(tests<N&&tries<400L*N+200000){ tries++; u8 l[8]; for(auto&x:l) x=(r()&1)?r()&1:r()&7; if(hold--<=0){ hold=r()%8; h=r()%3?0:r()%NINT; } bool ok=m.frame(INT[h],l,8); if(!ok||m.ram[0]!=1||r()%5000==0){ m.load(s0); m.s=sp; m.ram[0x342]=r()%4; m.ram[0x398]=1+r()%0x60; continue; } if(m.ram[0x301]||!m.ram[0x391]) continue; if(r()%300==0){ m.ram[0x342]=r()%4; m.ram[0x391]=0x60; m.ram[0x398]=1+r()%0x60; m.ram[0x324]=1+r()%9; }
        if(r()%6) continue; static u8 sm[2048]; memcpy(sm,m.ram,2048); memcpy(t.ram,sm,2048); t.load(t.ram); t.s=m.s; u8 ss=m.s; CANON=rule; canon(t.ram); int df=0; for(u16 q:KEY) df+=t.ram[q]!=sm[q]; if(!df) continue; if(wrong) t.ram[0x93]^=1; tests++; bool f=false; int at=0; hold=0;
        for(int i=0;i<300&&!f;i++){ for(auto&x:l) x=(r()&1)?r()&1:r()&7; if(hold--<=0){ hold=r()%8; h=r()%3?0:r()%NINT; } bool o1=m.frame(INT[h],l,8),o2=t.frame(INT[h],l,8); if(o1!=o2||m.usedluck!=t.usedluck) f=true; static const int B[]={0,0x90,0x50,0x301,0x398,0x391,0x342,0x324,0x323,0x3CB,0xBA,0x4A,0x3C3}; for(int b:B) if(((b==0x90||b==0x50)?m.ram[b]&0x7F:m.ram[b])!=((b==0x90||b==0x50)?t.ram[b]&0x7F:t.ram[b])) f=true; at=i; if(!o1||m.ram[0]!=1) break; }
        if(f){ fail++; wh[sm[0x90]&0x7F]++; } m.load(sm); m.s=ss; }
      printf(" r%d:%ld/%ld",rule,fail,tests); if(fail){ printf("("); int q=0; for(auto&x:wh) if(q++<6) printf("%02X:%d ",x.first,x.second); printf(")"); } } puts(""); fflush(stdout); } }
