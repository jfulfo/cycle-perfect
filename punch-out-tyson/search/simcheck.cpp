// full emulator against Sim: same inputs, compare RAM after every frame of a fight
#include "../src/sim.hpp"
#include <vector>
#include <chrono>
int main(int c,char**v){ load_rom(ROMFILE); Sim::init(); static Nes n; n.power(0,0); std::vector<u8> in; FILE*f=fopen(v[1],"rb"); int ch; while((ch=fgetc(f))!=EOF) in.push_back(ch); fclose(f); Sim::lean=c>2&&atoi(v[2]);
  static Sim s; bool on=false; u32 cmp=0,starts=0; u32 diff[2048]={0},first[2048]={0}; u64 ins=0; u32 mr=0;
  for(size_t i=0;i<in.size();i++){
    n.frame_run(in[i]); // ends at scanline 240, the handler has finished and the program waits
    bool fight=n.ram[4]>=0x80&&n.ram[0x1D]==0&&n.ram[0x1F]!=0&&(n.pc==0xAF06||n.pc==0xAF08);
    if(on){ if(!s.frame(in[i])){ printf("frame %zu: sim stopped %u at %04X\n",i,s.bad,s.badpc); on=false; continue; } ins+=s.ins_last; if(s.mainrun>mr) mr=s.mainrun; cmp++; bool d=false; for(int j=0;j<2048;j++) if(s.ram[j]!=n.ram[j]&&!(j>=0x1E0&&j<0x200)){ if(!diff[j]++) first[j]=i; if(j<0x1E0||j>=0x200) d=true; } if(!fight) on=false; (void)d; }
    else if(fight){ s.from(n); on=true; starts++; } }
  printf("frames compared %u, fights %u, instructions per frame %.0f, longest main run %u\n",cmp,starts,(double)ins/cmp,mr); int k=0; for(int j=0;j<2048;j++) if(diff[j]){ printf("%03X:%u@%u ",j,diff[j],first[j]); if(++k>150) break; } puts("");
  // speed
  auto t0=std::chrono::steady_clock::now(); static Sim q; q=s; u32 N=0; for(int r=0;r<20000;r++){ if(!q.frame(0)){ q=s; } N++; } double dt=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count(); printf("speed %.0f frames/s\n",N/dt); }
