/* Writes short movies that pass the edges of the barn and of the windmill at the heights on which the bounds depend, one per
   combination (barn: x 57-59, height, propeller phase; windmill: x 25-27, height, both phases).  edges.sh plays them in Stella and
   compares 28 RAM bytes on every frame: a contact seen or missed there would show up in the knock timer, the cooldown or the barn count. */
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
static uint64_t rs=88172645463325252ull;static uint32_t rn(uint32_t n){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (rs>>20)%n;}
static char sb[3][126][3],sw[3][126][3][3];
int main(int c,char**v){loadrom(v[1]);long tries=atol(v[3]);int seed=c>4?atoi(v[4]):0;for(int i=0;i<seed*1000;i++)rn(2);rs^=(uint64_t)seed*0x9E3779B97F4A7C15ull;int nf=0,nb=0,nw=0;char fn[300];
  M b0;power(&b0);frame(&b0,0);frame(&b0,IRES);
  for(long g=0;g<tries;g++){static int in[600];M m=b0;int n=2;in[0]=0;in[1]=IRES;int w=rn(8);for(int i=0;i<w;i++){in[n++]=0;frame(&m,0);}
    int kind=rn(2),top=kind?53+rn(9):30+rn(24),low=98+rn(24),slow=rn(3),news=0,ends=0;
    for(int i=0;i<330&&!ends;i++){int y=R(&m,0x8F),ty=R(&m,0xF3),x0=R(&m,0xE8),xb=R(&m,0xDF),id=R(&m,0xA4);
      int tgt=ty?low:id&&x0<12?low:top;int js=y>tgt+(int)rn(3)?1:y<tgt-(int)rn(3)?2:0; if(R(&m,0xAC))js=0;int bt=i==0||(slow?rn(slow+1)==0||xb>140||!ty:1);
      int x=js|(bt?IB:0);in[n++]=x;frame(&m,x);
      y=R(&m,0x8F);ty=R(&m,0xF3);x0=R(&m,0xE8);xb=R(&m,0xDF);id=R(&m,0xA4);int pa=R(&m,0x90),wa=R(&m,0x91);
      if(id==1&&!ty&&x0>=25&&x0<=27&&y>=55&&y<=62&&!R(&m,0xAC)&&!sw[x0-25][y][pa][wa]){sw[x0-25][y][pa][wa]=1;news=1;nw++;}
      if(id==2&&ty&&xb>=57&&xb<=59&&y>=98&&y<=122&&!R(&m,0xAC)&&!R(&m,0xD2)&&!sb[xb-57][y][pa]){sb[xb-57][y][pa]=1;news=1;nb++;}
      if(id==2&&ty&&xb<54)ends=1; if(id>2)ends=1;}
    if(news){sprintf(fn,"%s/s%d_%04d.input",v[2],seed,nf++);FILE*f=fopen(fn,"w");fputs("[Input]\n",f);for(int i=0;i<n;i++){int x=in[i];fprintf(f,"|%c....|%c%c..%c|.....|\n",x&IRES?'r':'.',x&IU?'U':'.',x&ID?'D':'.',x&IB?'B':'.');}fclose(f);}}
  printf("%d movies; barn edge combinations %d of 225, windmill %d of 216\n",nf,nb,nw);
  for(int x=57;x<=59;x++){printf(" barn x %d, heights without all three phases:",x);for(int y=98;y<=122;y++)if(sb[x-57][y][0]+sb[x-57][y][1]+sb[x-57][y][2]<3)printf(" %d",y);puts("");}
  for(int x=25;x<=27;x++){printf(" windmill x %d, phase pairs seen (of 9) at height 55..62:",x);for(int y=55;y<=62;y++){int k=0;for(int q=0;q<9;q++)k+=sw[x-25][y][q/3][q%3];printf(" %d",k);}puts("");}
  sprintf(fn,"%s/cover%d.txt",v[2],seed);FILE*f=fopen(fn,"w");for(int x=0;x<3;x++)for(int y=98;y<=122;y++)for(int q=0;q<3;q++)if(sb[x][y][q])fprintf(f,"barn %d %d %d\n",x+57,y,q);
  for(int x=0;x<3;x++)for(int y=55;y<=62;y++)for(int q=0;q<9;q++)if(sw[x][y][q/3][q%3])fprintf(f,"mill %d %d %d\n",x+25,y,q);fclose(f);
  return 0;}
