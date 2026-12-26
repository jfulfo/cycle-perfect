// Do the 21 button sets of the searches cover every way to press buttons? On the processor: for random Tyson states, all 31 directions (none, 15 values held or new) times A, B, Start (not, held, new) = 837 sets;
// the next memory (without the button bytes $D0-$DB and the stack) must be one of those that the 21 sets give with the same luck.   usage: tybtn STATES SEED BELL
#define TYSON
#define HELDTEST
extern unsigned char HELD;
#include "../../../../punch-out/search/src/relax.hpp"
#include "../../../../punch-out/search/src/boot.hpp"
#include "../src/decode.hpp"
#include <map>
#include <set>
#include <array>
#include <string>
#include "../src/tybell.hpp"
int main(int c,char**v){ load_rom(ROMFILE); Rx::init(); const long N=atol(v[1]); u64 r=atoll(v[2])*0x9E3779B97F4A7C15ull+1; auto rnd=[&]{ r^=r<<13; r^=r>>7; r^=r<<17; return (u32)(r>>20); }; static Nes n; tybell(n,v[3]); auto D=decode(PRG,Rx::hook); u8 bell[2048],cur[2048]; memcpy(bell,n.ram,2048); memcpy(cur,bell,2048); u8 sp=n.s,prg=n.prg; int since=0; long tested=0,reads=0,un=0,sets=0; std::map<std::array<int,5>,long> miss; std::map<int,long> where; std::map<std::string,long> DF;
  // the button bytes of any set: dn: 0 not, 1 held, 2 new
  auto run=[&](const u8*from,int dir,int dn,int A,int B,int S,u64 L,u8*q,Run&o){ memcpy(q,from,2048); static std::vector<Dec> E=D; (void)E; Pad p={(u8)dir,(u8)(dn==2),(u8)(A>0),(u8)(B>0),(u8)(S>0)}; // held buttons: the mark "new" ($D5,$D7,$D9 = 81) is 01 instead
      HELD=(A==1?1:0)|(B==1?2:0)|(S==1?4:0); frame(q,&D[0],PRG,sp,prg,p,L,20,o); HELD=0; };
  for(long i=0;tested<N;i++){ u64 L=(u64)rnd()<<32|rnd(); if(rnd()&1) L&=0x1249249249249249ull; int w=rnd()%6; if(since>3&&rnd()%16==0){ std::set<u64> S; std::vector<std::array<u8,2048>> AL; Run o; u8 q[2048]; auto h=[&]{ for(int a=0xD0;a<0xDC;a++) q[a]=0; for(int a=0x1E0;a<0x200;a++) q[a]=0; u64 x=o.odd+7; for(int a=0;a<2048;a+=8){ u64 y; memcpy(&y,q+a,8); x=(x^y)*0xff51afd7ed558ccdull; x^=x>>32; } return x; }; bool t0=false; for(int ii=0;ii<NINT;ii++){ run(cur,INT[ii].d2,INT[ii].d3?2:INT[ii].d2?1:0,INT[ii].a?2:0,INT[ii].b?2:0,INT[ii].start?2:0,L,q,o); if(!ii) t0=o.touched; S.insert(h()); std::array<u8,2048> al; memcpy(&al[0],q,2048); AL.push_back(al); } if(getenv("HOLDA")){ run(cur,0,0,1,0,0,L,q,o); S.insert(h()); std::array<u8,2048> al; memcpy(&al[0],q,2048); AL.push_back(al); } tested++; if(t0) reads++; sets+=S.size();
        for(int dir=0;dir<16;dir++) for(int dn=dir?1:0;dn<(dir?3:1);dn++) for(int A=0;A<3;A++) for(int B=0;B<3;B++) for(int T=0;T<3;T++){ run(cur,dir,dn,A,B,T,L,q,o); if(!S.count(h())){ int bd=99999; std::string bs; for(size_t j=0;j<AL.size();j++){ int df=0; std::string t; for(int a=0;a<2048;a++) if(!(a>=0xD0&&a<0xDC)&&!(a>=0x1E0&&a<0x200)&&AL[j][a]!=q[a]){ df++; if(df<9){ char m[24]; sprintf(m," %03X:%02X-%02X",a,AL[j][a],q[a]); t+=m; } } if(df<bd){ bd=df; bs=t; } } DF[bs]++; un++; miss[{dir,dn,A,B,T}]++; where[cur[0x50]<<8|cur[0x90]]++; } } }
      Run o; Pad p; int ii=w?(w<3?rnd()%NINT:0):rnd()%6; p={INT[ii].d2,INT[ii].d3,INT[ii].a,INT[ii].b,INT[ii].start}; frame(cur,&D[0],PRG,sp,prg,p,L,20,o); if(o.odd||cur[0]!=1||++since>2500){ memcpy(cur,bell,2048); since=0; } }
  for(auto&x:DF) printf("nearest result of the 21 sets differs at%s: %ld\n",x.first.c_str(),x.second); printf("%ld states (%ld read the buttons), %.2f different results of the 21 sets on average; of all 837 sets %ld results are NOT among them, %zu kinds of sets, %zu pairs of actions\n",tested,reads,(double)sets/tested,un,miss.size(),where.size()); int k=0; for(auto&x:miss) if(k++<25) printf("  direction %X %s A%d B%d S%d: %ld\n",x.first[0],x.first[1]==2?"new":"held",x.first[2],x.first[3],x.first[4],x.second); k=0; for(auto&x:where) if(k++<25) printf("  Mac %02X Tyson %02X: %ld\n",x.first>>8,x.first&255,x.second); }
u8 HELD=0;
