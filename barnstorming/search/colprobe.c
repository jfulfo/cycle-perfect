/* probe: which collision latches does the display kernel set, as a function of object positions */
#include "emu.h"
uint8_t ROM[4096];
static void topc(M*m,int pc){do step(m);while((m->PC|0xE000)!=pc);}
int main(int c,char**v){loadrom(v[1]);M b;power(&b);frame(&b,IRES);frame(&b,0);for(int i=0;i<70;i++)frame(&b,IB);
  topc(&b,0xF01B); /* start of display */
  int A[3]={ROM[0xE78],ROM[0xE79],ROM[0xE7A]},W[3]={ROM[0xED7],ROM[0xED8],ROM[0xED9]};
  for(int type=0;type<2;type++){
   printf("== %s\n",type?"barn (x=DF)":"windmill (x=E8)");
   for(int y=20;y<=125;y++){ int lo[4]={999,999,999,999},hi[4]={-1,-1,-1,-1},cnt[4]={0},n=0,differ=0;
    for(int x=type?0x18:0;x<(type?0xB8:0xA0);x++){int first=-1;
     for(int a=0;a<3;a++)for(int w=0;w<3;w++){ M m=b; 
      R(&m,0x8F)=y;R(&m,0x9A)=A[a];R(&m,0xA6)=W[w];R(&m,0xD0)=0;R(&m,0xE9)=R(&m,0xEA)=R(&m,0xEB)=0;R(&m,0xE1)=R(&m,0xE2)=R(&m,0xE3)=0;
      for(int i=0;i<4;i++)R(&m,0xB1+i)=0;
      R(&m,0xF4)=0xFF;
      if(type){R(&m,0xF3)=1;R(&m,0xDF)=x;int k;if(x>=0xA0)k=(x-0xA0)>>2;else k=6;
        R(&m,0xA2)=0xFF&ROM[0xCF4+k];R(&m,0xA3)=0xFE&ROM[0xCF4+k];
        int e=(x-0x18)&255;if(e>=0xE0)e=(e-0x60)&255;R(&m,0xE8)=e;}
      else {R(&m,0xF3)=0;R(&m,0xE8)=x;}
      tosync(&m);int h=0;for(int i=0;i<4;i++)if(R(&m,0xB1+i)&0x80){h|=1<<i;if(x<lo[i])lo[i]=x;if(x>hi[i])hi[i]=x;cnt[i]++;}
      if(first<0)first=h;else if(first!=h)differ++;n++;}}
    if(hi[0]>=0||hi[1]>=0||hi[2]>=0||hi[3]>=0){printf("y %3d:",y);for(int i=0;i<4;i++)if(hi[i]>=0)printf("  B%d x %d..%d (%d)",i+1,lo[i],hi[i],cnt[i]);printf(" anim-dependent %d\n",differ);}
   }}
}
