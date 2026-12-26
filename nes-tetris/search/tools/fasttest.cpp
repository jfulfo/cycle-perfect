// Plain core against fast core: every byte of the machine after every picture. usage: fasttest ROM MOVIE PICTURES ALIGN PAR FLAG RULE [SEED: random buttons after picture 2000] 
#include "fast.hpp"
#include <chrono>
#include <vector>
static double now(){ return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
int main(int c,char**v){ load_rom(v[1]); long E=atol(v[3]); int al=atoi(v[4]); Nes::parx=atoi(v[5]); int vb=atoi(v[6]); Nes::brq=atoi(v[7]); unsigned sd=c>8?atoi(v[8]):0; std::vector<u8> in(E+1); FILE*f=fopen(v[2],"rb"); E=fread(in.data(),1,E,f); if(sd){ unsigned r=sd; u8 h=0; for(long k=2000;k<E;k++){ r=r*1664525u+1013904223u; if((r>>16)%4==0){ h=r>>24; if((r>>8)%3) h=0; } in[k]=h; } }
  static Nes p,q; static Nes z; p.power(0,al); p.vbl=vb; memcpy((void*)&q,&p,sizeof p); double tp=0,tq=0; const long B=1000; long k=0; unsigned viol=0; long levels=0; u8 last=0;
  while(k<E){ memcpy((void*)&z,&p,sizeof p); long m=std::min(B,E-k); double t0=now(); for(long i=0;i<m;i++) p.frame_run(in[k+i]); double t1=now(); for(long i=0;i<m;i++) fast_frame(q,in[k+i]); double t2=now(); tp+=t1-t0; tq+=t2-t1; viol|=p.viol;
    if(memcmp(&p,&q,sizeof p)){ static Nes y; memcpy((void*)&p,&z,sizeof p); memcpy((void*)&y,&z,sizeof p); for(long i=0;i<m;i++){ p.frame_run(in[k+i]); fast_frame(y,in[k+i]); if(memcmp(&p,&y,sizeof p)){ printf("DIFFERENT after picture %ld:",k+i+1); for(size_t j=0;j<sizeof p;j++) if(((u8*)&p)[j]!=((u8*)&y)[j]) printf(" +%zu:%02X/%02X",j,((u8*)&p)[j],((u8*)&y)[j]); printf("\n pc %04X/%04X cyc %llu/%llu\n",p.pc,y.pc,(unsigned long long)p.cyc,(unsigned long long)y.cyc); return 1; } } puts("DIFFERENT between two pictures, equal when repeated?"); return 1; }
    k+=m; if(p.ram[0x64]!=last){ levels++; last=p.ram[0x64]; } }
  printf("%ld pictures: all %zu bytes equal at every block of 1000; level changes %ld, events seen %X; plain %.2f us, fast %.2f us a picture, %.1f times\n",E,sizeof p,levels,viol,tp/E*1e6,tq/E*1e6,tp/tq); }
