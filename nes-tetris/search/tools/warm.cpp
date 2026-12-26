// The console is switched on with the warm-start mark in $750-$754 and different things in the rest of RAM. Which bytes does the game keep, read, and does the movie still work?
// usage: warm ROM movie FRAMES
#define COLDCHECK
static long COLD[2048]; static bool WR[2048];
#include "nes.hpp"
#include <vector>
#include <string>
#include <string.h>
int main(int c,char**v){ load_rom(v[1]); Nes::brq=0; Nes::parx=0; long E=atol(v[3]); std::vector<u8> in(E); FILE*f=fopen(v[2],"rb"); if(fread(in.data(),1,E,f)!=(size_t)E) return 1; static const u8 W[5]={0x12,0x34,0x56,0x78,0x9A}; static Nes r,n; u64 seed=5; auto rnd=[&]{ seed^=seed<<13; seed^=seed>>7; seed^=seed<<17; return (u8)(seed>>24); };
  for(int kind=0;kind<6;kind++){ r.power(0,0); n.power(0,0); memset(COLD,0,sizeof COLD); memset(WR,0,sizeof WR); const char*nm[]={"all 00","all FF","random 1","random 2","random 3","only $700-$74F random"}; if(kind==1) memset(n.ram,255,2048); if(kind>=2&&kind<5) for(auto&b:n.ram) b=rnd(); if(kind==5) for(int i=0x700;i<0x750;i++) n.ram[i]=rnd(); memcpy(n.ram+0x750,W,5);
    long firstplay=-1,lost=-1,diffgame=-1; for(long k=0;k<E;k++){ static long cr[2048]; r.frame_run(in[k]); if(k==0){ memset(COLD,0,sizeof COLD); memset(WR,0,sizeof WR); } (void)cr; n.frame_run(in[k]); if(firstplay<0&&n.ram[0xC0]==4) firstplay=k; if(lost<0&&n.ram[0x68]==10) lost=k; if(k>400&&diffgame<0&&(memcmp(r.ram+0x400,n.ram+0x400,200)||memcmp(r.ram+0x60,n.ram+0x60,8))) diffgame=k; }
    printf("mark + %s: ",nm[kind]); std::string s; int d=0; for(int i=0;i<2048;i++) if(r.ram[i]!=n.ram[i]){ d++; if(d<=8){ char b[16]; sprintf(b," %03X",i); s+=b; } } int hs=0; for(int i=0x700;i<0x750;i++) hs+=r.ram[i]!=n.ram[i]; printf("play from picture %ld, board or piece first different at %ld, game over at %ld; at the end %d RAM bytes different (%d in 700-74F):%s; cycle %lld against %lld in the picture\n",firstplay,diffgame,lost,d,hs,s.c_str(),(long long)(3*n.cyc-n.fs),(long long)(3*r.cyc-r.fs)); fflush(stdout); } }
