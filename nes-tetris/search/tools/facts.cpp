// How often does each hardware fact come into play, and is a wrong version of it noticed? usage: facts ROM in.bin FRAMES [RULE ALIGN]     with RULE and ALIGN only the counts are made
#define FACTS
#include "nes.hpp"
#include <vector>
struct T{ u64 cyc; u32 h; u16 pc; }; 
int main(int c,char**v){ load_rom(v[1]); FILE*f=fopen(v[2],"rb"); long N=atol(v[3]); std::vector<u8> in(N); if(fread(in.data(),1,N,f)!=(size_t)N) return 1; bool one=c>4; Nes::brq=one?atoi(v[4]):0; int al=one?atoi(v[5]):0; static Nes n; std::vector<T> ref; std::vector<u32> gp;
  const char*what[]={"right","sprite copy always 513 cycles","no odd-picture skip","interrupt seen one cycle later","","reading $2002 does not clear the flag","","MMC1 takes the second of two writes in a row"}; static const u8 z[]={0x17,0x18,0x1A,0x62,0x64,0x70,0x71,0xBF};
  for(int m:{0,1,2,3,5,7}){ MUT=m; memset(FC_,0,sizeof FC_); if(one&&m) break; n.power(0,al); size_t k=0; long d1=-1,d2=-1,nd=0; bool bad=false; for(long i=0;i<N&&!bad;i++){ n.pad=in[i]; n.boundary=0; while(!n.boundary){ u32 q=n.nmis; n.one(); if(n.nmis!=q){ u32 h=0; for(int j=0;j<2048;j+=4){ u32 w; memcpy(&w,n.ram+j,4); h=h*31+w; } T t={n.cyc,h,n.nmi_pc}; if(one); else if(!m) ref.push_back(t); else if(k>=ref.size()||t.cyc!=ref[k].cyc||t.h!=h||t.pc!=ref[k].pc||t.h!=ref[k].h){ nd++; if(d1<0) d1=k+1; } k++; } n.skipidle(); if(n.viol&V_RAMEXEC){ bad=true; break; } }
      u32 g=0; for(int j=0x400;j<0x4C8;j++) g=g*31+n.ram[j]; for(u8 a:z) g=g*31+n.ram[a]; if(one); else if(!m) gp.push_back(g); else if(n.ram[0xC0]==4&&g!=gp[i]&&d2<0) d2=i; }
    if(!m) printf("%ld frames, %zu interrupts. Sprite copies %lu, of them 514 long %lu, begun while drawing %lu, sprite address not 0 %lu, not from page 2 %lu. Short pictures %lu. $2002 read %lu times, flag up %lu, interrupt cancelled %lu. Interrupt raised by writing $2000 %lu, cancelled %lu. MMC1 second writes ignored %lu\n",N,k,FC_[0],FC_[1],FC_[8],FC_[9],FC_[10],FC_[2],FC_[4],FC_[5],FC_[6],FC_[11],FC_[12],FC_[7]);
    else printf("WRONG: %s: %ld of %zu interrupts differ, first %ld; game position differs from frame %ld%s\n",what[m],nd,k,d1,d2,bad?"; the game CRASHED":""); fflush(stdout); } }
