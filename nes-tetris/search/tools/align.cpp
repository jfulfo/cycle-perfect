// Does the movie still work from other power-on states? Plays it under every alignment, RAM fill and branch rule we can set and
// compares the GAME position (board, pieces, counters, random numbers) with the reference at every frame.
// usage: align ROM in.bin
#include "nes.hpp"
#include <vector>
static u32 dig(const Nes&n){ u32 h=0; for(int i=0x400;i<0x4C8;i++) h=h*31+n.ram[i]; static const u8 z[]={0x17,0x18,0x19,0x1A,0x62,0x64,0x68,0x70,0x71,0x73,0x74,0x75,0xB1,0xB2,0xBF,0xC0,0xD8,0xD9,0xDA,0xDB}; for(u8 a:z) h=h*31+n.ram[a]; for(int i=0x3F0;i<0x3FE;i++) h=h*31+n.ram[i]; return h; }
int main(int c,char**v){ load_rom(v[1]); FILE*f=fopen(v[2],"rb"); std::vector<u8> in; int b; while((b=fgetc(f))!=EOF) in.push_back(b); std::vector<u32> ref(in.size()); static Nes n;
  for(int rnd=0;rnd<13;rnd++) for(int q=0;q<2;q++) for(int al=-1;al<=1;al++){ if(rnd>1&&(q||al!=(rnd%3)-1)) continue; Nes::brq=q; n.power(rnd==1?255:0,al); if(rnd>1){ u32 s=rnd*7919; for(int i=0;i<2048;i++){ s=s*1664525u+1013904223u; n.ram[i]=s>>24; } }
    if(!rnd&&!q&&al==-1){ Nes::brq=0; n.power(0,0); for(size_t i=0;i<in.size();i++){ n.frame_run(in[i]); ref[i]=dig(n); } n.power(0,al); }
    long first=-1,cnt=0; for(size_t i=0;i<in.size();i++){ n.frame_run(in[i]); if(n.ram[0xC0]==4&&i>700&&dig(n)!=ref[i]){ if(first<0) first=i; if(++cnt>5000) break; } if(n.viol&V_RAMEXEC) break; }
    printf("RAM %s, branch rule %d, picture %+d dot: ",rnd==0?"00":rnd==1?"FF":"random",q,al); if(n.viol&V_RAMEXEC) printf("CRASH (%s)\n",first<0?"no earlier difference":"after differences"); else if(first<0) printf("same game position in all %zu frames\n",in.size()); else printf("first difference at frame %ld, %ld%s frames differ\n",first,cnt,cnt>5000?"+":""); fflush(stdout); } }
