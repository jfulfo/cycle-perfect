// The time the game DRAWS on the screen (picture memory) against its own counter ($302, $304-$307), for a whole run from power-on. usage: screentime inputfile(one byte per picture) [align [pictures after its end]]
#include "../src/nes.hpp"
#include <string>
int main(int c,char**v){ load_rom(ROMFILE); static Nes n; n.power(0,atoi(c>2?v[2]:"0")); FILE*f=fopen(v[1],"rb"); int ch,p=0; std::string last; int m0=-1;
  for(int extra=0;extra<(c>3?atoi(v[3]):1500);){ ch=f?fgetc(f):EOF; if(ch==EOF){ if(f) fclose(f); f=0; ch=0; extra++; } n.frame_run(ch); p++; std::string s; for(int i=0;i+7<=2048;i++){ const u8*q=n.vram+i; if(q[1]==0x2C&&q[4]==0x25&&q[0]>=1&&q[0]<=4&&q[2]>=1&&q[2]<=6&&q[3]>=1&&q[3]<=10&&q[5]>=1&&q[5]<=10&&q[6]>=1&&q[6]<=10){ char z[40]; snprintf(z,40,"%d:%d%d.%d%d at %03X  ",q[0]-1,q[2]-1,q[3]-1,q[5]-1,q[6]-1,i); s+=z; } }
    if(n.ram[1]==0x0D&&n.ram[0]!=m0){ m0=n.ram[0]; printf("picture %d mode %02X\n",p,m0); } if(s!=last&&s.size()) printf("picture %d opponent %02X screen %s| counter %d:%d%d.%02d rest %02X\n",p,n.ram[1],s.c_str(),n.ram[0x302],n.ram[0x304],n.ram[0x305],n.ram[0x306],n.ram[0x307]); last=s; } }
