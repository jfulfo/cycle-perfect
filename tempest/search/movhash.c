// movhash MOVIE: same per-frame lines as replayp.lua (HF), from the engine. Prints the end state to stderr.
#include "core.h"
#include "load.h"
int main(int ac,char**av){ load_all(getenv("ROMDIR")?getenv("ROMDIR"):"local"); int n; u8*m=load_movie(av[1],&n); static S s; power_on(&s);
 for(int i=0;i<n&&!s.dead;i++){ s.in_b=m[2*i]; s.in_k=m[2*i+1]; run(&s); u32 h=0; for(int a=0;a<256;a++) h=h*31+s.ram[a]; for(int a=0x200;a<0x400;a++) h=h*31+s.ram[a];
  printf("%d %08X %02X%02X%02X %02X %02X\n",i+1,h,s.ram[0x42],s.ram[0x41],s.ram[0x40],s.ram[0x53],s.ram[0x50]); }
 fprintf(stderr,"f%d dead %d score %02X%02X%02X lives %02X wave %d nymphs %d flag %02X spikes",n,s.dead,s.ram[0x42],s.ram[0x41],s.ram[0x40],s.ram[0x48],s.ram[0x46]+1,s.ram[0x3ab],s.ram[0x455]); for(int l=0;l<16;l++) fprintf(stderr," %02X",s.ram[0x3ac+l]); fprintf(stderr,"\n"); }
