#include "dk.h"
#include "mk226.h"
static M m;
int main(int c,char**v){ rom_load(); int lv=c>1?atoi(v[1]):22, pos=c>2?atoi(v[2]):5; mk_start(&m,lv,pos,0,0,0x80);
  printf("mode %02x frame %u screen %d level %d\n",RAMB(&m,0x600A),m.frame,RAMB(&m,0x6227),RAMB(&m,0x6229));
  for(int a=0x6200;a<0x6230;a+=16){ printf("%04x:",a); for(int i=0;i<16;i++) printf(" %02x",RAMB(&m,a+i)); puts(""); }
  for(int a=0x6280;a<0x62C0;a+=16){ printf("%04x:",a); for(int i=0;i<16;i++) printf(" %02x",RAMB(&m,a+i)); puts(""); }
  for(int a=0x6300;a<0x6340;a+=16){ printf("%04x:",a); for(int i=0;i<16;i++) printf(" %02x",RAMB(&m,a+i)); puts(""); }
  for(int a=0x64A0;a<0x64E0;a+=16){ printf("%04x:",a); for(int i=0;i<16;i++) printf(" %02x",RAMB(&m,a+i)); puts(""); }
  puts("tiles (rows y, cols x)"); for(int y=2;y<32;y++){ printf("%02x ",y*8); for(int x=0;x<32;x++) printf("%02x",m.vid[(31-x)*32+y]); puts(""); }
  // idle until death, print timer events
  int f=0; u8 l1=0xff,l6=0xff,osc=0; while(RAMB(&m,0x600A)==0x0C&&f<3000){ dk_frame(&m); f++; if(RAMB(&m,0x62B1)!=l1||RAMB(&m,0x6386)!=l6||RAMB(&m,0x638C)!=osc){ l1=RAMB(&m,0x62B1); l6=RAMB(&m,0x6386); osc=RAMB(&m,0x638C); printf("game frame %d: 62B1=%d 6386=%d screen timer %02x 62B3=%d alive=%d\n",f,l1,l6,osc,RAMB(&m,0x62B3),RAMB(&m,0x6200)); } }
  printf("left play mode after %d frames, mode %02x, lag %u\n",f,RAMB(&m,0x600A),m.lag);
  FILE*o=fopen("private/look.bin","wb"); fwrite(m.vid,1,0x400,o); fwrite(m.spr,1,0x400,o); u8 p=m.palA+m.palB*2; fwrite(&p,1,1,o); fclose(o); }
