// Finds, in a real movie from power-on, places where one line clear crashes and another one available for the same piece is safe.
// Writes the movies (prefix + that one piece) and the measured limits. usage: crashpair ROM in.bin outprefix count brq
#include "plan.hpp"
#include <string>
typedef int64_t i64;
static Nes n;
// outcome when, at the first instruction of the scoring routine, the picture is moved by z CPU cycles
static bool okz(const Nes&c,const GS&e,int left,int z,u32*viol){ static Nes q; q=c; q.fs+=3*(i64)z; q.set_ev(); q.viol=0; for(int i=0;i<left+6;i++){ q.frame_run(0); if(q.viol&~V_LATEOAM){ *viol=q.viol; return false; } GS r=gs_of(q.ram); if(q.ram[0x68]==1){ r.held=e.held; return r.b==e.b&&r.cur==e.cur&&r.next==e.next&&r.cnt==e.cnt&&r.ri==e.ri&&r.lv==e.lv&&r.lo==e.lo&&r.hi==e.hi; } } *viol=0; return false; }
int main(int c,char**v){ if(!load_rom(v[1])) return 1; game_init(); int want=atoi(v[4]); Nes::brq=atoi(v[5]); n.power(0,0); std::vector<u8> in; { FILE*f=fopen(v[2],"rb"); int b; while((b=fgetc(f))!=EOF) in.push_back(b); fclose(f); }
  int got=0; u8 lastc=0; for(size_t i=0;i<in.size()&&got<want;i++){ n.frame_run(in[i]); if(n.ram[0x68]!=1||n.ram[0xC0]!=4||n.ram[0x1A]==lastc) continue; lastc=n.ram[0x1A]; if(n.ram[0x64]<150) continue; GS g=gs_of(n.ram); if(g.ri<0||n.ram[0x61]) continue;
    std::vector<Move> ms; moves_of(g,ms); struct R{Move m;int lo,hi;u32 vi;u64 cyc;Path P;}; std::vector<R> rs;
    for(auto&m:ms) if(m.lines){ Path P; run_path(g,m.o,m.x,0,P); GS e=g; apply(e,m); static Nes t; t=n; int j; spawn_after(P.n,m.y,m.lines,g.fc,&j); for(int f=1;f<j;f++) t.frame_run(f<=P.n?P.in[f-1]:0);
        t.boundary=0; t.pad=0; int guard=0; while(t.pc!=0x9B58&&guard++<100000) t.one(); if(guard>=100000) { continue; } u32 vi=0; R r; r.m=m; r.vi=0; r.cyc=t.cyc; r.P=P; r.lo=1; r.hi=-1; if(!okz(t,e,m.S-j,0,&vi)) r.vi=vi|0x100; else { r.lo=0; r.hi=0; while(r.lo>-30&&okz(t,e,m.S-j,r.lo-1,&vi)) r.lo--; while(r.hi<30&&okz(t,e,m.S-j,r.hi+1,&vi)) r.hi++; } rs.push_back(r); }
    int cr=-1,sf=-1; for(size_t k=0;k<rs.size();k++){ if(rs[k].vi&(V_RAMEXEC|V_JAM)) cr=k; if(!rs[k].vi) sf=k; } if(cr<0||sf<0) continue; got++;
    for(int w=0;w<2;w++){ R&r=rs[w?sf:cr]; std::string fn=std::string(v[3])+std::to_string(got)+(w?"_safe":"_crash")+".bin"; FILE*f=fopen(fn.c_str(),"wb"); fwrite(in.data(),1,i+1,f); for(int k=0;k<r.m.S+600;k++) fputc(k<r.P.n?r.P.in[k]:0,f); fclose(f);
      printf("%s: spawn frame %zu level %d lines %02X%02X clears %d scoring starts at cycle %lu spawnafter %d ; ",fn.c_str(),i+1,g.lv,g.hi,g.lo,r.m.lines,r.cyc,r.m.S); if(w) printf("safe for shifts %d..%d cycles\n",r.lo,r.hi); else printf("bad, flags %X\n",r.vi); } } }
