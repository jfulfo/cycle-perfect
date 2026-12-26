// zex FILE: the instruction exerciser on the fast emulator's processor core (flat memory, CP/M print calls)
#include <stdio.h>
#include <stdlib.h>
#include "z80.h"
typedef struct { Z80 z; u8 mem[65536]; } M; static inline u8 RD(M*m,u16 a){ return m->mem[a]; } static inline void WR(M*m,u16 a,u8 v){ m->mem[a]=v; } static inline u8 IN(M*m,u16 a){ return 0xff; } static inline void OUT(M*m,u16 a,u8 v){}
#include "z80core.inc"
#undef A
#undef F
int main(int c,char**v){ static M m; z80_tables(); FILE*f=fopen(v[1],"rb"); fread(m.mem+0x100,1,60000,f); m.mem[5]=0xC9; m.mem[6]=0; m.mem[7]=0xF0; m.z.pc.w=0x100; long T=0,n=0; for(;;){ u16 p=m.z.pc.w; if(p==0) break; if(p==5){ if(m.z.bc.b.l==2) putchar(m.z.de.b.l); else for(u16 a=m.z.de.w;m.mem[a]!='$';a++) putchar(m.mem[a]); fflush(stdout); } T+=z80_step(&m); n++; } printf("\ninstructions %ld, clocks %ld\n",n,T); }
