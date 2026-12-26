// All 14 fights: full emulator (Nes) against the handler-only simulator (Sim), random buttons, comparison of all 2 KB after every picture.
// usage: simall frames seed [lean]
#include "../src/sim.hpp"
#include "../src/boot.hpp"
#include <map>
#include <random>
int main(int c,char**v){ load_rom(ROMFILE); Sim::init(); int N=atoi(v[1]); Sim::lean=c>3; static Nes n,b0; static Sim s;
  int lo=c>4?atoi(v[4]):0,hi=c>5?atoi(v[5]):13; for(int k=lo;k<=hi;k++){ std::mt19937 r(atoi(v[2])+k); long cmp=0,starts=0,bad=0; std::map<int,long> D; std::map<int,int> oh,mh; std::map<int,long> bk; int bell=bootfight(n,k); b0=n; b0.fix(); long f3=0,glitch=0,restarts=0; int inc=n.ram[0x308]<<8|n.ram[0x309]; u32 fv=0; bool on=false; int mr=0; long outs=0;
    printf("%2d %-8s bell %d, $01=%d, bank %d idx %02X, clock +%04X, hearts %d%d opp health %d | ",k,OPN[k],bell,n.ram[1],n.ram[2],n.ram[3],inc,n.ram[0x323],n.ram[0x324],n.ram[0x398]); if(bell<0){ puts("no bell"); continue; }
    int hold=0; u8 b=0; int style=0; for(long i=0;i<N;i++){ if(hold--<=0){ hold=r()%12; static const u8 B[]={0,0x80,0x40,0x88,0x48,1,2,4,8,0x10,0x90,0x18,0}; b= r()%8? B[r()%13] : r()&255; }
      n.frame_run(b); bool fight=n.ram[4]>=0x80&&n.ram[0x1D]==0&&n.ram[0x1F]!=0&&(n.pc==0xAF06||n.pc==0xAF08); fv|=n.viol&~0x100;
      if(on){ if(!s.frame(b)){ bad++; on=false; } else { cmp++; if((int)s.mainrun>mr) mr=s.mainrun; if(s.prg!=n.prg) D[4096]++; bool d=false; for(int j=0;j<2048;j++) if(s.ram[j]!=n.ram[j]&&!(j>=0x1C0&&j<0x200)){ D[j]++; d=true; } if(d) on=false; } if(!fight) on=false; }
      if(!on&&fight){ s.from(n); on=true; starts++; }
      if(n.ram[0x68]==3){ f3++; if(n.ram[0x4A]==0) glitch++; } bk[n.prg]++;
      if(n.ram[1]!=k||i%6000==5999){ restarts++; n=b0; n.fix(); on=false; int w=r()%60; for(int q=0;q<w;q++) n.frame_run(0); } if(!fight) outs++; }
    printf("compared %ld (starts %ld, stops %ld), differing bytes:",cmp,starts,bad); for(auto&x:D) printf(" %03X:%ld",x.first,x.second); printf(" | longest main run %d, not in fight %ld, viol %X | $68=3: %ld (with $4A=0: %ld) restarts %ld\n",mr,outs,fv,f3,glitch,restarts); fflush(stdout); } }
