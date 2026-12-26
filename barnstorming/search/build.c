/* join an approach path and a chain path, choose a right-difficulty schedule that avoids every goose,
   replay on the full emulator from power-on, and write the movie as an input listing */
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
static int run(int*in,int n,int off,int max,int*lost,int show){ /* emulator */
  M m;power(&m);int left=0x10,g=0;
  for(int i=0;i<max;i++){frame(&m,i<n?in[i]:(n?in[n-1]&(ILA|IRA):0)); for(int k=1;k<4;k++)if(R(&m,0xAC+k)==0x30)g++;
    if(show&&i>off&&R(&m,0xD3)!=left){left=R(&m,0xD3);printf("  score %2d at movie frame %d, y %d x %d, IGT %X:%02X.%02X\n",10-((left>>4)*10+(left&15)),i,R(&m,0x8F),R(&m,0xDF),R(&m,0xB5)&15,R(&m,0xB6),R(&m,0xB7));}
    if(R(&m,0xB0)&0x80){*lost=g;return i;}}
  *lost=g;return -1;}
int main(int c,char**v){loadrom(v[1]);
  static int in[2000];int n=0;char*ln=0;size_t cap=0;int want=atoi(v[4]);
  in[n++]=0;in[n++]=IRES;
  FILE*f=fopen(v[2],"r");int ok=0;int ty=atoi(v[5]);
  while(getline(&ln,&cap,f)>0){int t,fx,y;sscanf(ln,"%d%d%d",&t,&fx,&y);if(y!=ty)continue;char*p=strchr(ln,':')+1,*q;for(;;){long x=strtol(p,&q,10);if(q==p)break;in[n++]=x;p=q;}ok=1;break;}
  fclose(f);if(!ok){puts("no approach");return 1;} int na=n;
  f=fopen(v[3],"r");ok=0;while(getline(&ln,&cap,f)>0){int F;sscanf(ln,"F %d",&F);if(F!=want)continue;char*p=strchr(ln,':')+1,*q;for(;;){long x=strtol(p,&q,10);if(q==p)break;in[n++]=x;p=q;}ok=1;}
  fclose(f);if(!ok){puts("no chain");return 1;}
  while(n&&!(in[n-1]&~(ILA|IRA)) && !(in[n-1]&ILA))n--; /* drop trailing neutral frames */
  for(int i=n;i>0;i--)if((in[i-1]&ILA)&&i+1<=n+2){in[i]|=in[i]&ILA?0:ILA;} /* the switch stays in A one more frame: BizHawk needs a release between toggles */
  if(in[n-1]&ILA||in[n]&ILA){while(in[n]&ILA)n++;n++;in[n-1]&=~ILA;}
  int g,best=-1,ba=0,bb=0;
  int r=run(in,n,1,1000,&g,0);printf("right switch untouched: finish %d, goose hits %d\n",r,g);
  if(r!=want+1||g){ static int t[2000];
    for(int a=2;a<170&&best<0;a+=4)for(int b=a;b<172&&best<0;b+=4){for(int i=0;i<n;i++)t[i]=in[i]|((i>=a&&i<b)?IRA:0);r=run(t,n,1,1000,&g,0);if(r==want+1&&!g){best=r;ba=a;bb=b;}}
    if(best<0){puts("no switch schedule found");return 1;} for(int i=ba;i<bb;i++)in[i]|=IRA; printf("right switch in A for frames %d..%d\n",ba,bb-1);}
  r=run(in,n,1,1000,&g,1);printf("finish frame %d, movie length %d, goose hits %d\n",r,n,g);
  f=fopen(v[6],"w");fprintf(f,"# movie frame: held inputs. R=Reset U/D=joystick B=button A=left difficulty in A position, r=right difficulty in A position\n");
  for(int i=0;i<n;i++){fprintf(f,"%d ",i);int x=in[i];if(x&IRES)fputc('R',f);if(x&IU)fputc('U',f);if(x&ID)fputc('D',f);if(x&IB)fputc('B',f);if(x&ILA)fputc('A',f);if(x&IRA)fputc('r',f);if(!x)fputc('.',f);fputc('\n',f);}
  fclose(f);return 0;}
