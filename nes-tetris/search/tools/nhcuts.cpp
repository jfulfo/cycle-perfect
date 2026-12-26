// Start states for the full check in segments with NesHawk (neshawk/nh.cs).
// usage: nhcuts ROM movie A E RULE ALIGN PARITY STEP OUT     OUT: one record per cut: picture (8 bytes), clock position (32), RAM 2048, video memory 2048, palette 32, sprites 256
// A cut is put on the first picture from each multiple of STEP on at which the game waits in play with the usual registers. A and E are always cuts. Also OUT.tpl: one picture per clock position among the first 20,000.
#include "nes.hpp"
#include <string>
#include <map>
#include <string.h>
static void key(const Nes&n,char*b){ memset(b,0,32); sprintf(b,"%04X_%lld_%d_%d",n.nmi_pc,(long long)(3*n.nmi_cyc-n.fs),(int)((n.nmi_cyc^Nes::parx)&1),n.odd); }
static void step(Nes&n,u8 b,char*k){ u64 last=n.nmis; n.pad=b; n.boundary=0; while(!n.boundary){ n.one(); if(n.nmis!=last){ last=n.nmis; key(n,k); } n.skipidle(); } }
static bool usual(const Nes&n){ return Nes::inwait(n.pc)&&n.ram[0xC0]==4&&n.ctrl==0x90&&n.mask==0x1E&&n.mctl==0x10&&n.mchr0==3&&n.mchr1==3&&n.mprg==0; }
int main(int c,char**v){ load_rom(v[1]); Nes::findwaits(); FILE*f=fopen(v[2],"rb"); setvbuf(f,0,_IOFBF,1<<20); long A=atol(v[3]),E=atol(v[4]); Nes::brq=atoi(v[5]); Nes::parx=atoi(v[7]); long S=atol(v[8]); std::string on=v[9]; FILE*o=fopen((on+".tmp").c_str(),"wb"),*t=fopen((on+".tpl").c_str(),"w"); static Nes n,at,atA; char k[32],kA[32]; n.power(0,atoi(v[6])); std::map<std::string,long> T; long next=S,cuts=0,bad=0; std::string warn;
  auto rec=[&](const Nes&m,long p,const char*ky){ long long q=p; fwrite(&q,8,1,o); fwrite(ky,1,32,o); fwrite(m.ram,1,2048,o); fwrite(m.vram,1,2048,o); fwrite(m.pal,1,32,o); fwrite(m.oam,1,256,o); cuts++; if(!T.count(ky)){ bad++; printf("clock position %s at %ld has no template\n",ky,p); } };
  for(long p=0;p<E;p++){ int b=fgetc(f); if(b==EOF) return 2; if(p==20000) fclose(t); bool cut=p==A||(p>=next&&p>20000&&usual(n)&&(p<A-2000||p>A)&&p<E-2000); if(p==A&&!usual(n)) puts("A is not a usual picture"); if(cut) at=n; bool idle=usual(n); step(n,b,k); if(p==A){ atA=at; memcpy(kA,k,32); } if(cut){ rec(at,p,k); while(next<=p) next+=S; }
    if(p>=600&&p<20000&&idle&&!T.count(k)){ T[k]=p; fprintf(t,"%s %ld\n",k,p); } }
  bool same=!memcmp(n.ram,atA.ram,2048)&&!memcmp(n.vram,atA.vram,2048)&&!memcmp(n.pal,atA.pal,32)&&!memcmp(n.oam,atA.oam,256); rec(n,E,kA); fclose(o); rename((on+".tmp").c_str(),on.c_str()); printf("%ld cuts, %ld without template, %zu templates; memory at E %s memory at A\n",cuts,bad,T.size(),same?"==":"DIFFERENT FROM"); }
