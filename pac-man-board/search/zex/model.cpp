// zex FILE: the instruction exerciser on the gate model's processor (instruction part unchanged, pins replaced by flat memory)
#include CORE
int main(int c,char**v){ static Board b; FILE*f=fopen(v[1],"rb"); fread(b.mem+0x100,1,60000,f); b.mem[5]=0xC9; b.mem[6]=0; b.mem[7]=0xF0; Cpu z(b,b.mem); z.pc=0x100; long n=0; for(;;){ if(z.pc==0) break; if(z.pc==5){ if(z.r[1]==2) putchar(z.r[3]); else for(u16 a=z.pr(1);b.mem[a]!='$';a++) putchar(b.mem[a]); fflush(stdout); } z.step(); n++; } printf("\ninstructions %ld, clocks %ld\n",n,z.t); }
