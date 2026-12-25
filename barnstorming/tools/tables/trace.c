/* Writes the emulator's variables after every frame, for checks/ModelCheckMain.lean (which compares them with the Lean rules).
   trace ROM movie.input...            one game per movie, from power-on
   trace ROM idle                      a game left alone until it stands still
   trace ROM random SEED GAMES         random play from power-on, with Reset now and then */
#include "emu.h"
#include "movie.h"
uint8_t ROM[4096];
static uint64_t rs;static uint32_t rn(uint32_t n){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (rs>>20)%n;}
#define P(a) R(&m,a)
static void out(M m,int in){int on=P(0xCF)&1,fin=P(0xB0)>>7,left=P(0xD3);left=left==0xAA?0:(left>>4)*10+(left&15);
  printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d",in,P(0x81),on,P(0xD1)!=0,fin,P(0xA8),P(0x8F),P(0xD5),P(0xD6),P(0xD8),P(0xD7),P(0xDA),P(0xD9),P(0xE8),P(0xDF),P(0xF3)!=0,P(0xA4),P(0xB1)>>7,
    P(0xAC),P(0xAA),P(0xAB),P(0xD2),left,P(0xD0),P(0xA5),P(0xDC),P(0xF1),P(0xF2),P(0x90),P(0x91));
  for(int k=1;k<4;k++)printf(" %d %d %d %d %d %d %d",P(0xE8+k),P(0xE0+k)&15,P(0xC2+k),P(0xC5+k),P(0xED+k),P(0xB1+k)>>7,P(0xAC+k));
  putchar('\n');}
int main(int c,char**v){loadrom(v[1]);
  if(c>2&&!strcmp(v[2],"idle")){puts("9999");M m;power(&m);for(int i=0;i<33600;i++){int in=i==1?IRES:i==400||i==33500?IB:i>=401&&i<520?IB|IU:i>33501&&i<33520?IL:0;frame(&m,in);out(m,in);if(P(0xB0)>>7)break;}return 0;}
  if(c>4&&!strcmp(v[2],"random")){rs=strtoull(v[3],0,10)*0x9E3779B97F4A7C15ull+1;
    for(int g=0;g<atoi(v[4]);g++){puts("9999");M m;power(&m);int w=rn(6),js=0,bt=1,la=0,ra=rn(2),mode=rn(3),n=200+rn(1800),tgt=60;
      for(int i=0;i<n;i++){int in;
        if(i<w)in=rn(3)?0:IB; else if(i==w||!rn(700))in=IRES|(rn(2)?IB:0);
        else{int y=P(0x8F),ty=P(0xF3),xb=P(0xDF),x0=P(0xE8);if(!rn(50))ra^=1;
          if(mode==0){if(!rn(1+rn(12)))js=rn(4);if(!rn(30))bt=rn(2);if(!rn(30))la^=1;}
          else{if(!rn(50)||mode==2)tgt=ty?(xb>170?60:mode==2?100+(g%18):90+rn(36)):(x0>20?50:90);js=y>tgt?1:y<tgt?2:0;bt=mode==2?(xb>70||!rn(3)||!ty):rn(4)>0;la=P(0xD2)>=79||!rn(60);}
          in=js|(bt?IB:0)|(la?ILA:0)|(ra?IRA:0);}
        frame(&m,in);out(m,in);if(P(0xB0)>>7)break;}}
    return 0;}
  for(int k=2;k<c;k++){static int in[100000];int n=readmovie(v[k],in,99000);M m;power(&m);puts("9999");
    for(int i=0;i<n+80;i++){int x=i<n?in[i]:(in[n-1]&(ILA|IRA));frame(&m,x);out(m,x);if(P(0xB0)>>7)break;}}
  return 0;}
