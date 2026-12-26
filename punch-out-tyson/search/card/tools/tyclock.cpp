// Does the game read the clock before 1:30 in Tyson's fight? On the processor: random play from the bell; every state is played one picture at its own clock and at other clocks; the next memory must be the same but for the clock.   usage: tyclock PICTURES SEED BELL KEYFILE (only places the game reads count: the key and KEYFILE.fix)
#define TYSON
#include "../../../../punch-out/search/src/relax.hpp"
#include "../../../../punch-out/search/src/boot.hpp"
#include "../src/decode.hpp"
#include "../src/tybell.hpp"
#include <map>
#include <set>
#include <string>
int main(int c,char**v){ load_rom(ROMFILE); Rx::init(); static Nes n; tybell(n,v[3]); auto D=decode(PRG,Rx::hook); const long N=atol(v[1]); u64 r=atoll(v[2])*0x9E3779B97F4A7C15ull+1; auto rnd=[&]{ r^=r<<13; r^=r>>7; r^=r<<17; return (u32)(r>>20); }; u8 bell[2048],cur[2048]; memcpy(bell,n.ram,2048); memcpy(cur,bell,2048); const int INC=bell[0x308]<<8|bell[0x309];
  static bool rd_[2048]; { FILE*g=fopen(v[4],"rb"); u32 nk; fread(&nk,4,1,g); u16 x; for(u32 i=0;i<nk;i++){ fread(&x,2,1,g); rd_[x]=true; } fclose(g); g=fopen((std::string(v[4])+".fix").c_str(),"rb"); while(fread(&x,2,1,g)==1) rd_[x]=true; fclose(g); }
  auto setc=[&](int f,u8*r){ long h=(long)f*INC; r[0x307]=h&255; h>>=8; int s=h/100; r[0x306]=h%100; r[0x305]=s%10; r[0x304]=s%60/10; r[0x302]=s/60; r[0x311]=0xC0-s; }; auto isc=[](int a){ return (a>=0x302&&a<=0x307)||a==0x311; };
  long tests=0,bad=0; std::map<std::pair<int,int>,long> own,oth; std::map<int,long> where,places; int since=0,len=1000,clk=0; for(long i=0;i<N;i++){ int w=rnd()%6,ii=w?(w<3?rnd()%NINT:0):rnd()%6; Pad p={INT[ii].d2,INT[ii].d3,INT[ii].a,INT[ii].b,INT[ii].start}; u64 L=(u64)rnd()<<32|rnd(); if(rnd()&1) L&=0x1249249249249249ull; u8 a[2048]; memcpy(a,cur,2048); Run o; frame(a,&D[0],PRG,n.s,n.prg,p,L,20,o); if(!o.odd) for(int k=0;k<3;k++){ int f= k==0?rnd()%60:rnd()%1808; u8 b[2048]; memcpy(b,cur,2048); setc(f,b); Run q; frame(b,&D[0],PRG,n.s,n.prg,p,L,20,q); tests++; bool df=q.odd!=o.odd||q.used!=o.used; int pl=-1; for(int x=0;x<2048;x++) if(!isc(x)&&rd_[x]&&a[x]!=b[x]){ df=true; if(pl<0) pl=x; } if(df){ bad++; own[{since<60?since:clk/100*100+1000,0}]++; oth[{f<60?f:f/100*100+1000,0}]++; where[cur[0x50]<<8|cur[0x90]]++; places[pl]++; } }
    if(o.odd||a[0]!=1||since>len||clk>1800){ memcpy(cur,bell,2048); since=0; clk=0; len=rnd()%2?1900:rnd()%80; continue; } clk+= a[0x307]!=cur[0x307]||a[0x306]!=cur[0x306]; memcpy(cur,a,2048); since++; }
  printf("%ld tests, %ld different\n",tests,bad); auto pr=[](const char*t,std::map<std::pair<int,int>,long>&m){ printf("%s:",t); for(auto&x:m) printf(" %d(%ld)",x.first.first,x.second); puts(""); }; pr("own clock (from 60 on in hundreds, plus 1000)",own); pr("other clock",oth); printf("actions:"); for(auto&x:where) printf(" %02X/%02X(%ld)",x.first>>8,x.first&255,x.second); printf("\nfirst place:"); for(auto&x:places) printf(" %03X(%ld)",x.first,x.second); puts(""); }
