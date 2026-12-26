// The same RAM sums as `nh speed` (neshawk/nh.cs) from this emulator. usage: ramhash ROM movie N RULE ALIGN PARITY
#include "nes.hpp"
int main(int c,char**v){ load_rom(v[1]); Nes::findwaits(); FILE*f=fopen(v[2],"rb"); long N=atol(v[3]); Nes::brq=atoi(v[4]); Nes::parx=atoi(v[6]); static Nes n; n.power(0,atoi(v[5])); for(long p=1;p<=N;p++){ n.frame_run(fgetc(f)); if(p%1000==0){ u32 h=2166136261u; for(int i=0;i<0x755;i++) h=(h^n.ram[i])*16777619u; printf("%ld %08X\n",p,h); } } }
