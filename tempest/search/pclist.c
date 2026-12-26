// pclist MOVIE [MOVIE...]: the addresses of all instructions that the recordings execute, for engine/gen.py. Compile without AOT.
#include <stdint.h>
static uint8_t seen[65536];
#define ON_OP(pc) seen[pc]=1;
#include "core.h"
#include "load.h"
int main(int ac,char**av){ load_all(getenv("ROMDIR")?getenv("ROMDIR"):"local");
 for(int a=1;a<ac;a++){ int n; u8*m=load_movie(av[a],&n); static S s; power_on(&s); for(int i=0;i<n&&!s.dead;i++){ s.in_b=m[2*i]; s.in_k=m[2*i+1]; run(&s); } free(m); }
 for(int i=0;i<65536;i++) if(seen[i]) printf("%04X\n",i); }
