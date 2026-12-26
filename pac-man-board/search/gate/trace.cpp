// trace MOVIE FRAMES L OUT RAMOUT [FROM]: fast emulator: start time (CPU clocks) and address of every instruction, I = interrupt accepted; RAM at every frame end
#include <cstdio>
#include <cstdlib>
#include <vector>
extern "C" { void f_init(int); void f_in(int,int); int f_wrap(); int f_step(); long f_time(); unsigned char*f_mem(); void f_regs(unsigned short*); void f_setcyc(int); void f_run(); }
int main(int c,char**v){ FILE*f=fopen(v[1],"rb"); std::vector<unsigned char> mv(20000000); size_t n=f?fread(mv.data(),1,mv.size(),f)/2:0; long N=atol(v[2]),F0=c>6?atol(v[6]):0; const char*d=getenv("DIP"); f_init(d?strtol(d,0,16):0xC9); f_setcyc(atoi(v[3])-3); FILE*o=fopen(v[4],"w"),*g=fopen(v[5],"wb"); long fr=0; auto inp=[&](long k){ f_in(k<(long)n?mv[2*k]:0,k<(long)n?mv[2*k+1]:0); }; inp(0); for(;fr<F0;fr++){ inp(fr); f_run(); } inp(fr); N+=F0;
  while(1){ if(f_wrap()){ fr++; inp(fr); fwrite(f_mem(),1,4096,g); fprintf(o,"V\n"); if(fr>=N) break; } unsigned short r[8]; f_regs(r); long t=f_time(); int i=f_step(); if(i) fprintf(o,"I %ld\n",t); else fprintf(o,"%ld %04X\n",t,r[0]); } }
