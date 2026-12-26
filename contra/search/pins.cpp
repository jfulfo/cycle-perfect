// pins contra.nes contra.starts in.ev atframe k out.ev : puts a pause (Start, k frames, Start, player 1) into the inputs at "atframe"; prints the number of frames put in. Buttons only.
#include "common.hpp"
#include "nesfast.hpp"
#include "contra_frame.hpp"
#include "keep.hpp"
int main(int c,char**v){ load_rom(v[1]); loadlegal(v[2]); fast_init(); auto x=loadev(v[3]); u32 at=atoi(v[4]); int k=atoi(v[5]); static Nes t; boot(t); vector<Ev> y; size_t i=0; for(;i<x.size()&&t.frame<at;i++){ frame_fast(t,x[i]); y.push_back(x[i]); } u8 pa=t.pad&0xEF,pb=t.pad2; u32 f0=t.frame; auto st=[&](u8 a,u8 b){ Ev e{a,b,0,0,0}; frame_fast(t,e); y.push_back(e); }; int g=0; while(!t.ram[0x25]&&g++<8) st(g%2?pa|0x10:pa,pb); if(!t.ram[0x25]){ puts("0"); return 1; } for(int q=0;q<k;q++) st(pa,pb); g=0; while(t.ram[0x25]&&g++<8) st(g%2?pa|0x10:pa,pb); if(t.ram[0x25]){ puts("0"); return 1; } int n=t.frame-f0; for(;i<x.size();i++) y.push_back(x[i]); save(v[6],y); printf("%d\n",n); }
