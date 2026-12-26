// Files for a test on a console: the bytes for a device that counts latches, the first pieces, and the time at which each level begins.
// Built on a copy of emulator/nes.hpp in which PS counts the latches (see tools/device.sh).   usage: handover ROM movie OUTDIR
#include "nes.hpp"
#include <string>
#include <vector>
static const char*NAME(int o){ return o<4?"T":o<8?"J":o<10?"Z":o==10?"O":o<13?"S":o<17?"L":"I"; }
int main(int c,char**v){ load_rom(v[1]); Nes::findwaits(); std::string d=v[3]; FILE*f=fopen(v[2],"rb"),*b=fopen((d+"/buttons.bin").c_str(),"wb"),*p=fopen((d+"/first_pieces.txt").c_str(),"w"),*l=fopen((d+"/levels.txt").c_str(),"w"); Nes::brq=1; Nes::parx=0; static Nes n; n.power(0,-1); PS=0; int x,last=-1,num=0,lv=-1; long k=0,L=0;
  auto clock=[&](char*s){ double t=k/60.0988; sprintf(s,"%d:%02d:%04.1f",(int)t/3600,(int)t/60%60,t-60*((int)t/60)); };
  char s[40]; fprintf(p,"piece  next  time after power-on (h:min:s)\n"); fprintf(l,"level counter  time after power-on (h:min:s)  picture\n");
  while((x=fgetc(f))!=EOF){ int q=PS; n.frame_run(x); k++; if(PS!=q){ if(PS!=q+2){ puts("not two latches"); return 1; } fputc(x,b); L++; }
    if(n.ram[0xC0]==4&&n.ram[0x68]!=0){ if(n.ram[0x64]!=lv){ lv=n.ram[0x64]; clock(s); fprintf(l,"%d  %s  %ld\n",lv,s,k); } if(n.ram[0x1A]!=last&&n.ram[0x68]==1){ last=n.ram[0x1A]; if(++num<=40){ clock(s); fprintf(p,"%s  %s  %s\n",NAME(n.ram[0x62]),NAME(n.ram[0xBF]),s); } } } }
  printf("%ld pictures, %ld bytes for the device\n",k,L); }
