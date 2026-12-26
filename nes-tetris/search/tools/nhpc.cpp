// The same lines as neshawk/play.lua writes, from our emulator. usage: nhpc ROM movie N RULE ALIGN PARITY SHIFT
#include "nes.hpp"
#include <vector>
int main(int c,char**v){ load_rom(v[1]); long N=atol(v[3]); Nes::brq=atoi(v[4]); Nes::parx=atoi(v[6]); int sh=atoi(v[7]); std::vector<u8> in(N+sh+1); FILE*f=fopen(v[2],"rb"); if(fread(in.data(),1,N+sh,f)<1) return 1; static Nes n; n.power(0,atoi(v[5])); u64 last=n.nmis; for(long k=1;k<=N;k++){ n.pad=in[k-1+sh]; n.boundary=0; while(!n.boundary){ n.one(); if(n.nmis!=last){ last=n.nmis; printf("%04X %02X",n.nmi_pc,(u8)(n.nmi_s-3)); if(last%40==0){ long h=0; for(int q=0;q<0x755;q++) h=(h*31+n.ram[q])%1000003; printf(" %ld",h); } puts(""); } n.skipidle(); } } }
