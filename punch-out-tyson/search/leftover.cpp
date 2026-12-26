// The cells a career game carries into the Tyson fight: every place that writes them during whole games, with the values. Movies, and the movies' fights played on with random buttons (WILD pictures each, from the bell).
// usage: leftover WILD movie...
#define NESTRACE
#include "../src/key.hpp"
#include <map>
#include <set>
#include <random>
static std::map<int,std::map<int,std::set<int>>> W; static bool il[2048]; static bool on=false; static int OPP; static std::map<int,std::set<int>> last[16]; static void NW(int a,int pc,int prg,int d){ if(on&&il[a]) W[a][pc>=0xA000?pc:prg<<16|pc].insert(d); }
static const int C[]={0x3A,0x3B,0x3C,0x3D,0x328,0x329,0x32A,0x32B,0x32C,0x344,0x3B0,0x4D0,0x4D1,0x4D2,0x4D3,0x50D,0x50E,0x52D,0x52E,0x56D,0x56E,0x580,0x581,0x582,0x583,0x584,0x585,0x586,0x587,0x588,0x589,0x58A,0x58B,0x58C,0x58D,0x58E,0x58F};
int main(int c,char**v){ load_rom(ROMFILE); for(int x:C) il[x]=true; int wild=atoi(v[1]); std::mt19937 r(3); static Nes n,k; auto B=[&]{ return n.ram[4]==0xFF&&n.ram[0]==1&&n.ram[0x300]==1; }; auto end=[&](int o){ for(int x:C) last[o&15][x].insert(n.ram[x]); };
  for(int i=2;i<c;i++){ std::vector<u8> in; FILE*f=fopen(v[i],"rb"); int ch; while((ch=fgetc(f))!=EOF) in.push_back(ch); fclose(f); n.power(0,0); on=true; bool was=false,fight=false; int o=0; for(u8 b:in){ n.frame_run(b); if(fight&&n.ram[0]!=1){ fight=false; end(o); } bool now=B(); if(now&&!was&&!fight){ fight=true; o=n.ram[1]; if(wild){ k=n; for(int z=0;z<6;z++){ n=k; int h=0,q=0; for(int t=0;t<wild&&n.ram[0]==1;t++){ if(h--<=0){ q=r()%3?r()&0xCF:0; h=r()%8; } n.frame_run(q); } end(o); } n=k; } } was=now; } }
  puts("writers over whole games (place: values):"); for(int x:C){ printf(" %03X:",x); for(auto&p:W[x]){ printf(" %05X{",p.first); int j=0; for(int d:p.second) if(j++<10) printf("%s%02X",j>1?" ":"",d); printf("%s}",p.second.size()>10?" ..":""); } puts(""); }
  puts("values at the end of a fight, by opponent 00..0C, cells that are ever not 0:"); for(int x:C){ bool nz=false; for(int o=0;o<13;o++) for(int d:last[o][x]) nz|=d>0; if(!nz){ printf(" %03X always 0\n",x); continue; } printf(" %03X:",x); for(int o=0;o<13;o++){ printf(" "); int j=0; for(int d:last[o][x]) if(j++<4) printf("%s%02X",j>1?",":"",d); if(last[o][x].size()>4) printf(".."); } puts(""); } }
