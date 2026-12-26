// The same stick play on other levels: T in the frozen emulator there.  usage: xfer MOVIE(with the level starts) LEVEL,LEVEL.. FROMLEVEL EVENTMOVIE...
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vector>
#include <string>
#include "play.h"
#include "conv.h"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); int o_true(int lev,const u8*in,int n,int best,int*stick,int*ie,int*s0,int*s1,int*past); }
int main(int c,char**v){ /* the inputs of one level of a movie, one byte a frame, as a start for sweep on another game */ o_init(); static G g; static u8 in[400000]; int n=o_seed(v[1],atoi(v[2]),&g,in,400000); if(n<0) return 1; FILE*f=fopen(v[3],"wb"); fwrite(in,1,n,f); fclose(f); printf("%d frames\n",n); }
