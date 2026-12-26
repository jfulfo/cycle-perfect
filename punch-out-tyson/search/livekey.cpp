// Which bytes outside the reduced state does one frame read before it has written them? For every state of a file, all inputs, all luck (plain core).
// Such a byte has the value of the template in the searches, so each one must be shown harmless. usage: livekey start.bin statefile(phase+key) every
// WALK=n: n pictures of random play from every state instead of one picture with everything; REC=bytes per entry of the file
#define RXTRACE
#include "../src/canon.hpp"
#include <map>
#include <set>
static u8 W[2048]; static bool IK[2048]; static std::map<int,std::map<int,long>> B; static Rx m; static bool on=false;
static void rh(u16 a,u16 pc){ a&=0x7FF; if(on&&!W[a]&&!IK[a]) B[a][pc|(pc<0xA000?m.prg<<16:0)]++; } static void wh(u16 a){ if(on) W[a&0x7FF]=1; }
static void fix(u8*r){ r[0x398]=r[0x399]=0x40; r[0x391]=r[0x392]=0x60; r[0x323]=1; r[0x324]=5; r[0x321]=r[0x322]=0; r[0x397]=0; r[0x390]=1; if(r[0x347]>8) r[0x347]=0xFF; }
int main(int c,char**v){ load_rom(ROMFILE); Rx::init(); static Nes n; n.power(0,0); bell(n,v[1]); m.from(n); u8 l0[1]; for(int i=0;i<3;i++) m.frame(INT[0],l0,0); initkey(m.ram); static u8 TP[2048],b[2048]; memcpy(TP,m.ram,2048); fix(TP); u8 sp=m.s; for(int a:KEY) IK[a]=1; for(int a:{0x398,0x399,0x391,0x392,0x323,0x324,0x321,0x322,0x397,0x390,0x347}) IK[a]=1; RH=rh; WH=wh; FILE*g=fopen(v[2],"rb"); u8 k[MAXK+1]; long st=0,fr=0,i=0; int ev=atoi(v[3]);
  int REC=getenv("REC")?atoi(getenv("REC")):KN+1, WK=getenv("WALK")?atoi(getenv("WALK")):0; u32 r=4711; auto rnd=[&]{ r^=r<<13; r^=r>>17; r^=r<<5; return r; }; static u8 kk[512]; long downs=0;
  if(WK){ while(fread(kk,1,REC,g)==(size_t)REC){ if(i++%ev) continue; st++; memcpy(b,TP,2048); unpack(kk+1,b); fix(b); m.load(b); m.s=sp; int hold=0,ii=0; for(int f=0;f<WK;f++){ if(hold--<=0){ ii=rnd()%3?rnd()%NINTC:0; hold=rnd()%6; } u8 l2[24]; for(int z=0;z<24;z++) l2[z]=rnd()&1; memset(W,0,2048); memset(W+0xD0,1,12); if(st%4==0&&f==5&&m.ram[0x398]) m.ram[0x398]=m.ram[0x399]=1; on=true; bool ok=m.frame(INT[ii],l2,24); on=false; fr++; if(!m.ram[0x398]) downs++; if(!ok||m.ram[0]!=1) break; } } }
  else
  while(fread(k,1,KN+1,g)==(size_t)KN+1){ if(i++%ev) continue; st++; memcpy(b,TP,2048); unpack(k+1,b); fix(b); int NI=1; for(int ii=0;ii<NI;ii++){ u8 lk[24]; int nl=0; while(1){ m.load(b); m.s=sp; memset(W,0,2048); memset(W+0xD0,1,12); on=true; m.frame(INT[ii],lk,nl); on=false; fr++; if(ii==0&&nl==0) NI=m.touched?NINT:1; int used=m.usedluck; for(int q=nl;q<used;q++) lk[q]=0; int q=used-1; while(q>=0&&lk[q]+1>=m.opt[q]) q--; if(q<0) break; lk[q]++; nl=q+1; } } }
  printf("%ld states, %ld frames; read before written, not in the reduced state:\n",st,fr); for(auto&x:B) if(x.first<0x100||x.first>=0x200){ printf(" %03X:",x.first); int j=0; for(auto&p:x.second) if(j++<10) printf(" %X:%04X(%ld)",p.first>>16,p.first&0xFFFF,p.second); puts(""); } long s=0; for(auto&x:B) if(x.first>=0x100&&x.first<0x200) s++; printf(" stack bytes: %ld\n",s); }
