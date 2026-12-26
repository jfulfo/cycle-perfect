#include "nes.hpp"
int main(int c,char**v){ load_rom(v[1]); static Nes n; n.power(0); FILE*f=fopen(v[2],"rb"),*g=fopen(v[3],"wb"); int a,b; while((a=fgetc(f))!=EOF&&(b=fgetc(f))!=EOF){ n.frame_run(a,b); fwrite(n.ram,1,2048,g); if(n.trip&~T_MISALIGN){ printf("trip %02X pc %04X from %04X frame %u\n",n.trip,n.trip_pc,n.trip_from,n.frame); break; } } }
