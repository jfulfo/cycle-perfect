// Another emulator's RAM ($000-$754) at the end of a picture differs from ours. Is it our own state a few instructions earlier or later?
// The picture is played again one instruction at a time, and on for 3,000 more; every state is compared with the other one's.
// usage: moment ROM movie ALIGN RULE LIST    LIST: lines "PICTURE HASH" (hash as in tools/ramhash.cpp) or "PICTURE RAM-in-hex [pc XXXX s XX]"
#include "nes.hpp"
#include "game.hpp"
#include "fast.hpp"
#include <vector>
#include <string>
#include <iostream>
#include <sstream>
#include <fstream>
static u32 hash(const u8*r){ u32 h=2166136261u; for(int i=0;i<0x755;i++) h=(h^r[i])*16777619u; return h; }
int main(int c,char**v){ load_rom(v[1]); game_init(); Nes::findwaits(); FILE*f=fopen(v[2],"rb"); std::vector<u8> in; { int b; while((b=fgetc(f))!=EOF) in.push_back(b); } Nes::brq=atoi(v[4]); static Nes n,pre,m; n.power(0,atoi(v[3])); std::ifstream L(v[5]); std::string line; long k=0; int fit=0,all=0,near=0,ex=0;
  while(std::getline(L,line)){ std::istringstream s(line); long p; std::string x,w1,w2,w3,w4; s>>p>>x>>w1>>w2>>w3>>w4; bool full=x.size()>8; std::vector<u8> t; u32 want; if(full){ for(size_t i=0;i+1<x.size();i+=2) t.push_back(strtol(x.substr(i,2).c_str(),0,16)); want=hash(t.data()); } else want=strtoul(x.c_str(),0,16);
    for(;k<p-1;k++) fast_frame(n,in[k]); pre=n; fast_frame(n,in[k]); k++; m=pre; m.pad=in[p-1]; m.boundary=0; std::vector<std::string> hits; long i=0,end=-1; std::vector<std::pair<long,int>> at; u64 cend=0; std::vector<u64> cy; std::vector<int> pc,sp;
    while(end<0||i<end+3000){ if(end<0&&m.boundary){ end=i; cend=m.cyc; if(memcmp(m.ram,n.ram,2048)) puts("  slow and fast core differ here"); m.pad=in[p]; } if(hash(m.ram)==want&&(!full||!memcmp(m.ram,t.data(),0x755))) at.push_back({i,0}); cy.push_back(m.cyc); pc.push_back(m.pc); sp.push_back(m.s); m.one(); i++; }
    all++; int nd=0; std::string cells; if(full) for(int a=0;a<0x755;a++) if(n.ram[a]!=t[a]){ char q[40]; sprintf(q," %03X:%02X/%02X",a,t[a],n.ram[a]); cells+=q; nd++; }
    printf("picture %ld level %d, ours at %04X, work not finished: %s; ",p,n.ram[0x64],n.pc,Nes::inwait(n.pc)?"no":"yes"); if(at.empty()) printf("NO state of ours equals the other one"); else { int wpc=w1=="pc"?strtol(w2.c_str(),0,16):-1,wsp=w1=="pc"?strtol(w4.c_str(),0,16):-1; int exact=0; for(auto&q:at) if(pc[q.first]==wpc&&sp[q.first]==wsp) exact=1; fit++; ex+=exact; std::pair<long,int> b=at[0]; for(auto&q:at) if(labs(q.first-end)<labs(b.first-end)) b=q; printf("equal to ours %+ld instructions, %+ld cycles away, at %04X s %02X",b.first-end,(long)(cy[b.first]-cend),pc[b.first],sp[b.first]); if(wpc>=0) { printf("; same address %04X and stack pointer %02X with this RAM: %s",wpc,wsp,exact?"yes":"NO"); if(!exact){ long e=at.back().first; for(auto&q:at) if(q.first>=b.first&&q.first-b.first<200) e=q.first; long j=e; while(j<(long)pc.size()&&!(pc[j]==wpc&&sp[j]==wsp)) j++; if(j<(long)pc.size()) printf(", but %ld instructions (%ld cycles) after the last state with this RAM",j-e,(long)(cy[j]-cy[e])); near+=j-e<=8; } } } printf("; %d cells other/ours:%s\n",nd,cells.c_str()); fflush(stdout); }
  printf("%d of %d moments: RAM $000-$754 is our own, a little earlier or later; address and stack pointer (where given) go with that RAM in %d, follow within 8 instructions in %d\n",fit,all,ex,near); }
