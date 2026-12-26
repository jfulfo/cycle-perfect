// Pictures from the last knockdown to the next bell: published buttons, no buttons, and tapping single buttons. What does the player control there? usage: between
#include "../src/nes.hpp"
#include "../src/boot.hpp"
#include <string>
static int tobell(Nes n,int mode,const std::vector<u8>&in,int i){ static const u8 B[]={0,0,0x10,0x80,0x40,0x20,0xD0}; int s=i; bool left=false; for(;i-s<9000;i++){ u8 b= mode==0?(i<(int)in.size()?in[i]:0): ((i>>1)&1)?B[mode]:0; u8 p=n.ram[0x300]; n.frame_run(b); if(n.ram[0]!=1) left=true; if((left||s==0)&&bellnow(n)&&!p) return i+1-s; } return -1; }
int main(){ load_rom(ROMFILE); auto in=readf("local/tas/tas.in"); static Nes n; n.power(0,0); auto line=[&](const char*w,int i){ printf("%-22s published %d | none %d | Start %d | A %d | B %d | Select %d | A+B+Start %d\n",w,tobell(n,0,in,i),tobell(n,1,in,i),tobell(n,2,in,i),tobell(n,3,in,i),tobell(n,4,in,i),tobell(n,5,in,i),tobell(n,6,in,i)); fflush(stdout); };
  line("power-on to bell 1",0); int kd=0; for(int i=0;i<(int)in.size();i++){ u8 h=n.ram[0x398]; n.frame_run(in[i]); if(n.ram[0]!=1) kd=0; if(n.ram[0]==1&&h&&!n.ram[0x398]&&(++kd==3||(n.ram[1]==0)||n.ram[1]==4||(n.ram[1]==3&&kd==2))){ char z[40]; sprintf(z,"after %s (%d)",OPN[n.ram[1]],i+1); line(z,i+1); } } }
