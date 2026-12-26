/* rule audit: what each movie does, read from the game's own variables and program counter while it runs */
#include "emu.h"
#include "movie.h"
uint8_t ROM[4096];
int main(int c,char**v){static int in[20000];loadrom(v[1]);for(int a=2;a<c;a++){int n=readmovie(v[a],in,19000);M m;power(&m);
  int modes=0,sel=0,res=0,p2=0,lr=0,ud=0,left=0,scores=0,otherbarn=0,back=0,fwd=0,byswitch=0,byheight=0,gh=0,wm=0,ltog=0,rtog=0,lastin=-1,resinplay=0,minlen=0,played=0,cnt=0,maxgeese=0; char hits[512]="";
  int hy=0;
  for(int i=0;i<n+200;i++){int x=i<n?in[i]:in[n-1]&(ILA|IRA);int pv=i?(i-1<n?in[i-1]:x):0; if((x^pv)&ILA)ltog++; if((x^pv)&IRA)rtog++;
    if(x&ISEL)sel++; if(x&IRES){res++;if(played)resinplay++;} if(x&(IL|IR))lr++; if((x&3)==3)ud++; if(i<n&&((x&~(ILA|IRA))||((x^pv)&(ILA|IRA))))lastin=i;
    int k0=R(&m,0xAC),y=R(&m,0x8F),xb=R(&m,0xDF),idx=R(&m,0xA4),g[4],l0=R(&m,0xD3);for(int k=1;k<4;k++)g[k]=R(&m,0xAC+k);
    frame(&m,x); if(R(&m,0xCF)&&!played){played=1;left=R(&m,0xD3);l0=left;} if(!played)continue; cnt++;
    if(R(&m,0x80))modes++; if(R(&m,0xD3)!=l0){scores++;if(idx!=2)otherbarn++;}
    if(!k0&&R(&m,0xAC)){int w=ROM[0xC00+idx]&1;if(w)wm++;if(R(&m,0xAA)==2)back++;else fwd++;if(y<100)byheight++;else byswitch++;sprintf(hits+strlen(hits)," t=%d(%s,%s)",i-1,y<100?"moved up":"switch",(i-1)&1?"odd":"even");hy=R(&m,0x8F);}
    if(k0==1&&!R(&m,0xAC))sprintf(hits+strlen(hits),"%+d",R(&m,0x8F)-hy); /* measured height change over the knock */
    for(int k=1;k<4;k++)if(R(&m,0xAC+k)==48&&!g[k])gh++;
    if(R(&m,0xB0)&0x80){printf("%s\n  last input on frame %d (movie length %d); finish on frame %d; clock %X:%02X.%02X (%d frames of play)\n",v[a],lastin,n,i,R(&m,0xB5)&15,R(&m,0xB6),R(&m,0xB7),cnt);break;}}
  printf("  game mode variable nonzero on %d frames; Select %d, Reset %d (during play %d), left/right %d, up+down together %d\n",modes,sel,res,resinplay,lr,ud);
  printf("  barns scored %d, not on the first barn %d; knocks: backward %d, forward %d, windmill %d; goose hits %d\n",scores,otherbarn,back,fwd,wm,gh);
  printf("  knocks caused by left switch %d, by moving up %d; left switch changes %d, right switch changes %d\n  knocks at%s\n",byswitch,byheight,ltog,rtog,hits);}
}
