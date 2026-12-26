/* From every state just after a scoring frame, leave the joystick alone and the switches fixed: does the game ever score again? */
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
int main(int c,char**v){loadrom(v[1]);tables(v[2]);long n=0,again=0,high=0,fell=0;int maxidx=0;uint32_t r=1;
  for(int la=0;la<2;la++)for(int y=100;y<=119;y++)for(int fx=0;fx<16;fx++)for(int vx=16;vx<=37;vx++)for(int par=0;par<4;par++)for(int pa=0;pa<3;pa++)for(int g=0;g<2;g++){int wa=(n/7)%3;
    S s;m_init(&s);s.on=1;s.idx=2;s.type=1;s.kst=0xFF;s.f=100+par;s.y=y;s.fx=fx;s.vx=vx;s.dx=1;s.xb=57;s.x0=33;s.pa=pa;s.wa=wa;s.cd=0x50;s.left=9;s.hit[0]=1;
    if(g){for(int k=1;k<4;k++){r=r*1103515245u+12345;s.gt[k]=4;s.gx[k]=1+(r>>16)%160;s.gc[k]=s.gx[k]<ROM[0xD0A]?4:0;s.gf|=ROM[0xCF0+k];}}
    n++; for(int t=0;t<1500;t++){if(!s.fallT&&s.vx<10&&!s.tmr[0])fell++;m_frame(&s,la?ILA:0);if(s.idx>maxidx)maxidx=s.idx;if(s.left!=9){again++;if(again<4)printf("scores again: A=%d y %d fx %d vx %d par %d after %d frames idx %d\n",la,y,fx,vx,par,t+1,s.idx);break;}} if(s.y>=95)high++; }
  printf("%ld start states, 1500 frames each: %ld ever score again (furthest building index %d); still at y>=95 at the end: %ld; frames on which the plane could sink: %ld\n",n,again,maxidx,high,fell);}
