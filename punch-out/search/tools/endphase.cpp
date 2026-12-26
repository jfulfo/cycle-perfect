// Last knockdown -> fight over -> (nothing pressed) for every value of the picture counter $1E set by hand one picture before the last hit. Shows how the waiting is tied to the counter. usage: endphase RAMFILE-less INPUT PICTURE(of the last hit)
#include "../src/nes.hpp"
#include "../src/boot.hpp"
int main(int c,char**v){ load_rom(ROMFILE); auto in=readf(v[1]); for(int a=2;a<c;a++){ long P=atol(v[a]); static Nes n,l; n.power(0,0); for(long i=0;i<P-1;i++) n.frame_run(in[i]); l=n; u8 now=l.ram[0x1E]; printf("fight %d, counter now %02X\n",l.ram[1],now); for(int d=0;d<64;d++){ n=l; n.ram[0x1E]=now-d; int i=1; for(;i<2500;i++){ n.frame_run(i==1&&P-1<(long)in.size()?in[P-1]:0); if(n.ram[0]!=1) break; } printf(" %d:%d",d,i); } puts(""); fflush(stdout); } }
