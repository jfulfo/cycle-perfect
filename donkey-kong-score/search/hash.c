// hash FILE.in : the RAM hash that mame/score.lua prints (RAM 6000-6BFF and 7400-77FF at every interrupt entry), from our emulator
#ifndef FIXED // -DFIXED: the fixed-wait model (DMA wait always 8n+4 cycles, no sound processor)
#define WITH_SND
#endif
#include "z80.h"
static void snap(void*);
#define NMIHOOK(m) snap(m)
#include "dk.h"
#include "movie.h"
static u64 h; static int n; static void snap(void*p){ M*m=p; static u8 s[0x1000]; memcpy(s,m->ram,0xC00); memcpy(s+0xC00,m->vid,0x400); for(int i=0;i<0x200;i++) h=h*1000003+((u64*)s)[i]; n++; if(n%20000==0) printf("  RAM hash after %d interrupts: %016lx\n",n,h); }
static M m; int main(int c,char**v){ rom_load(); dk_reset(&m,0x80); FILE*f=fopen(v[1],"rb"); u8 b[2]; int k=0; while(fread(b,1,2,f)==2){ mv_fr(&m,0,b[0],b[1]); k++; } printf("RAM hash after %d interrupts: %016lx (%d frames)\n",n,h,k); }
