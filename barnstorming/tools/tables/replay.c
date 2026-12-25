#include "emu.h"
#include "movie.h"
uint8_t ROM[4096];
int main(int c,char**v){static int in[100000];loadrom(v[1]);int n=readmovie(v[2],in,99000);int off=c>3?atoi(v[3]):0;int vb=c>4;
  M m;power(&m);for(int i=0;i<off;i++)frame(&m,0);
  int prevb=-1;
  for(int i=0;i<n+400;i++){frame(&m,i<n?in[i]:(in[n-1]&(ILA|IRA)));
    if(vb)printf("%4d f%02X y%3d vy%2d vx%2d dx%2d x0 %3d xB %3d t%02X hit %02X kn %2d st %02X cd %2d barns %02X idx %d geese %02X:%02X %3d %3d %3d time %X%02X.%02X\n",i,R(&m,0x81),R(&m,0x8F),R(&m,0xD5),R(&m,0xD6),(int8_t)R(&m,0xD8),R(&m,0xE8),R(&m,0xDF),R(&m,0xF3),R(&m,0xB1),R(&m,0xAC),R(&m,0xAA),R(&m,0xD2),R(&m,0xD3),R(&m,0xA4),R(&m,0xD0),R(&m,0xA5),R(&m,0xE9),R(&m,0xEA),R(&m,0xEB),R(&m,0xB5),R(&m,0xB6),R(&m,0xB7));
    if(R(&m,0xD3)!=prevb){printf("frame %d barns left %02X y %d x %d time %X%02X.%02X lines %d\n",i,R(&m,0xD3),R(&m,0x8F),R(&m,0xDF),R(&m,0xB5)&15,R(&m,0xB6),R(&m,0xB7),m.line);prevb=R(&m,0xD3);}
    if(R(&m,0xB0)&0x80){printf("FINISHED at movie frame %d (movie length %d), in-game time %X:%02X.%02X\n",i,n,R(&m,0xB5)&15,R(&m,0xB6),R(&m,0xB7));return 0;}}
  puts("did not finish");return 1;}
