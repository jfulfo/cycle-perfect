// One table of all bells of the Tyson fight we have. For every bell: the cells of the compared state (src/key.hpp) and of a list that are NOT written between the end of the
// fight before (or power-on) and the bell = what an earlier fight can leave behind, whatever its value; and the values of all cells that differ anywhere.
// usage: allbells listfile name=movie ...   movie: one byte of buttons per picture from power-on; name starting with '+': after the movie Tyson wins (no buttons), then the same movie again (rematch), begun W pictures later (name '+W')
#define NESTRACE
#include "../src/key.hpp"
#include <map>
#include <set>
static int WP[2048]; static bool WA=true; static void NW(int a,int pc,int prg,int d){ if(WA) WP[a]=pc>=0xA000?pc:prg<<16|pc; }
int main(int c,char**v){ load_rom(ROMFILE); mkkey(); std::set<int> K(KEY.begin(),KEY.end()),L=K; FILE*f=fopen(v[1],"r"); int a; while(fscanf(f,"%x",&a)==1) L.insert(a); fclose(f); struct Q{ std::string w; std::vector<u8> r; std::vector<int> wp; }; std::vector<Q> all; static Nes n; auto B=[&]{ return n.ram[4]==0xFF&&n.ram[0]==1&&n.ram[0x300]==1; };
  for(int i=2;i<c;i++){ std::string s=v[i]; size_t e=s.find('='); std::string nm=s.substr(0,e); std::vector<u8> in; f=fopen(s.c_str()+e+1,"rb"); if(!f){ printf("no file for %s\n",nm.c_str()); continue; } int ch; while((ch=fgetc(f))!=EOF) in.push_back(ch); fclose(f); n.power(0,0); memset(WP,0,sizeof WP); bool was=false,fight=false; int bells=0,got=0; std::string seen;
    auto step=[&](int b){ n.frame_run(b); if(fight&&n.ram[0]!=1){ fight=false; memset(WP,0,sizeof WP); } bool now=B(); if(now&&!was&&!fight){ fight=true; bells++; char q[9]; sprintf(q," %02X",n.ram[1]); seen+=q; if(n.ram[1]==0x0D){ got++; all.push_back({nm+"#"+std::to_string(got),std::vector<u8>(n.ram,n.ram+2048),std::vector<int>(WP,WP+2048)}); } } was=now; };
    for(u8 b:in) step(b); int g=0; while(!fight&&g++<3000) step(0); if(nm[0]=='+'){ g=0; while(fight&&g++<20000) step(0); for(int q=0;q<atoi(nm.c_str()+1);q++) step(0); for(u8 b:in) step(b); g=0; while(!fight&&g++<3000) step(0); }
    printf("%-10s pictures %zu, fights %d (opponents%s), Tyson bells %d\n",nm.c_str(),in.size(),bells,seen.c_str(),got); }
  printf("\nnot written since the fight before (or power-on), cells watched %zu:\n",L.size()); for(auto&q:all){ printf(" %-10s",q.w.c_str()); int k=0; for(int x:L) if(!q.wp[x]){ printf(" %03X%s=%02X",x,K.count(x)?"":"*",q.r[x]); k++; } printf("  [%d; * = outside the compared state]\n",k); }
  puts("\nwritten in every path, but with different values (cell: value by writer):"); for(int x:L){ std::set<int> s; bool w=true; for(auto&q:all){ s.insert(q.r[x]); if(!q.wp[x]) w=false; } if(s.size()<2) continue; printf(" %03X%s%s:",x,K.count(x)?"":"*",w?"":" (not always written)"); for(auto&q:all) printf(" %02X/%05X",q.r[x],q.wp[x]); puts(""); }
  std::set<int> d; for(int x:L){ std::set<int> s; for(auto&q:all) s.insert(q.r[x]); if(s.size()>1) d.insert(x); } printf("\ncells that differ between the %zu bells: %zu\n",all.size(),d.size()); }
