// The same measurement as mesen/margin.lua on our emulator: play unaided to the given frame, then shift the picture by z cycles
// when the scoring routine starts, and report the outcome 6 frames later.
#include "nes.hpp"
int main(int c,char**v){ load_rom(v[1]); Nes::brq=atoi(v[6]); static Nes n,q; n.power(0,0); FILE*f=fopen(v[2],"rb"); static unsigned char in[4000000]; long N=fread(in,1,sizeof in,f); long after=atol(v[3]); long k=0; while(k<after){ n.frame_run(in[k++]); }
  n.pad=in[k]; n.boundary=0; while(n.pc!=0x9B58){ n.one(); if(n.pc!=0x9B58) n.skipidle(); if(n.boundary){ n.boundary=0; n.pad=in[++k]; } }
  printf("scoring starts: frame %ld cycle %llu\n",k,(unsigned long long)n.cyc); int p=-9; for(int z=atoi(v[4]);z<=atoi(v[5]);z++){ q=n; q.fs+=3*z; q.set_ev(); q.viol=0; long j=k; int left=6; while(left){ q.one(); q.skipidle(); if(q.boundary){ q.boundary=0; q.pad=in[++j]; left--; } } int r=(q.viol&(V_RAMEXEC|V_JAM))!=0; if(r!=p) printf("%s from %d; ",r?"crash":"ok",z); p=r; } puts(""); }
