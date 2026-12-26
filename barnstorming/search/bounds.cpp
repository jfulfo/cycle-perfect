/* Two bounds that close the argument for the knock-back cycles.
   (1) least total length of nine consecutive cycles, ignoring height completely, from every (parity, fraction);
   (2) no goose, wherever it is when a cycle starts, can change the plane's speed after the knock is over. */
#include <vector>
#include <array>
#include <set>
#include <map>
#include <algorithm>
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
using namespace std;
/* one cycle: score at frame t (parity p of t), fraction fx after it, x=57. Hit at t+1, x=92 at t+35, speed 0 at t+36. */
static void cycle(int p,int fx,bool last,map<int,set<int>>&out){ /* out: length -> set of fx after the next score */
  set<array<int,3>> cur; cur.insert({0,fx,92}); /* vx,fx,x after tau=36 */
  for(int tau=37;tau<=90;tau++){ set<array<int,3>> nx; int f=(p+tau)&1;
    for(auto&a:cur)for(int b=0;b<2;b++)for(int l=0;l<2;l++){ int vx=a[0]; if(!f)vx=b?min(37,vx+1):vx<24?vx+1:vx>24?vx-1:vx; int q=vx-(l?vx/16:0)+a[1];int dx=q/16,nf=q%16;
      if(a[2]<=58&&a[2]>=48){ if(tau>=80&&(last||a[2]-dx>=57))out[tau].insert(nf); if(!last)continue; }
      int x=a[2]-dx; if(x<48||(!last&&x<58))continue; nx.insert({vx,nf,x}); }
    cur.swap(nx);} }
int main(int c,char**v){loadrom(v[1]);tables(v[2]);
  map<int,set<int>> T[2][16],Tl[2][16]; for(int p=0;p<2;p++)for(int f=0;f<16;f++){cycle(p,f,false,T[p][f]);cycle(p,f,true,Tl[p][f]);}
  puts("shortest possible cycle (height ignored) by parity of the scoring frame and fraction:");
  for(int p=0;p<2;p++){printf(" %s frame:",p?"odd ":"even");for(int f=0;f<16;f++)printf(" %d",T[p][f].empty()?-1:T[p][f].begin()->first);puts("");}
  int B[10][2][16]; for(int p=0;p<2;p++)for(int f=0;f<16;f++){B[0][p][f]=0;}
  for(int n=1;n<=9;n++)for(int p=0;p<2;p++)for(int f=0;f<16;f++){int best=9999; auto&X=n==1?Tl[p][f]:T[p][f]; for(auto&e:X)for(int g:e.second)best=min(best,e.first+B[n-1][(p+e.first)&1][g]);B[n][p][f]=best;}
  puts("shortest nine cycles (first to tenth score):");for(int p=0;p<2;p++){printf(" %s t1:",p?"odd ":"even");for(int f=0;f<16;f++)printf(" %d",B[9][p][f]);puts("");}
  /* earliest ninth score with even hit parity etc: eight non-final cycles */
  int E[9][2][16][2];for(int a=0;a<2;a++)for(int p=0;p<2;p++)for(int f=0;f<16;f++)for(int e=0;e<2;e++)E[0][p][f][e]=p==e?0:9999;
  for(int n=1;n<=8;n++)for(int p=0;p<2;p++)for(int f=0;f<16;f++)for(int e=0;e<2;e++){int best=9999;for(auto&q:T[p][f])for(int g:q.second)best=min(best,q.first+E[n-1][(p+q.first)&1][g][e]);E[n][p][f][e]=best;}
  puts("shortest eight cycles so that the ninth score falls on an even / odd frame:");for(int p=0;p<2;p++){int a=9999,b=9999;for(int f=0;f<16;f++){a=min(a,E[8][p][f][0]);b=min(b,E[8][p][f][1]);}printf(" %s t1: %d / %d\n",p?"odd ":"even",a,b);}
  for(int k=0;k<3;k++){int lo=999,hi=-1,yl=999,yh=-1;for(int y=0;y<106;y++)for(int x=0;x<162;x++)for(int q=0;q<18;q++)if((&TG[k][y][x][0][0][0])[q]){lo=min(lo,x);hi=max(hi,x);yl=min(yl,y+20);yh=max(yh,y+20);}printf("goose lane %d: contact possible for x %d..%d, y %d..%d\n",k+1,lo,hi,yl,yh);}
  /* (2) */
  bool ct[3][162][2];for(int k=0;k<3;k++)for(int x=0;x<162;x++)for(int g=0;g<2;g++){ct[k][x][g]=false;for(int y=0;y<106;y++)for(int q=0;q<9;q++)if((&TG[k][y][x][g][0][0])[q])ct[k][x][g]=true;}
  for(int g=0;g<2;g++){int lo=999,hi=-1;for(int k=0;k<3;k++)for(int x=0;x<162;x++)if(ct[k][x][g]&&(!g||x<98)){lo=min(lo,x);hi=max(hi,x);}printf("contact x range, %s: %d..%d\n",g?"two copies (x<98)":"one goose",lo,hi);}
  int lastEvent=-1,spd=-1;map<int,int> gmin;
  for(int k=1;k<4;k++)for(int p=0;p<2;p++){
    set<array<int,6>> cur; /* gx gc gt tmr hit flagged */
    for(int x=0;x<=0xA0;x++)for(int gt=0;gt<=4;gt+=4)for(int gc=0;gc<=gt;gc+=4)for(int tm=0;tm<=48;tm++)for(int h=0;h<2;h++)for(int fl=0;fl<2;fl++){
      /* reachable shapes only: the second copy is drawn only left of the table limit (plus the 2 px a hit adds), and a
         latch is always fresh, because the next frame either uses it or clears it unless x becomes 0, and contact needs x>=9 */
      if(!fl&&(x||gc))continue; /* the game zeroes x when it drops the flag */ if(gc&&x>=ROM[0xD06+gt]+2)continue; if(h&&!ct[k-1][x][gc?1:0])continue; cur.insert({x,gc,gt,tm,h,fl});}
    int dlo=-1,dhi=3; /* move in force when the cycle's first frame moves the geese: that of the scoring frame */
    dlo=0;
    for(int tau=1;tau<=84;tau++){ set<array<int,6>> nx; int f=(p+tau)&1;
      for(auto&a:cur)for(int dx=dlo;dx<=dhi;dx++){ int gx=a[0],gc=a[1],gt=a[2],tm=a[3],h=a[4],fl=a[5];
        if(fl){int P=gx?gx:0xA0;int n=(P-(uint8_t)(dx-1))&255; if(n&&n<0xA1){gc=0;if(n<ROM[0xD06+gt])gc=gt;gx=n;}else if(gc){gx=ROM[0xD01+gc];gc=0;gt=0;}else{fl=0;gx=0;gt=4;}}
        if(tm){tm--;if(gx){gx+=2;h=0;}}else if(h){tm=48;lastEvent=max(lastEvent,tau);if(tau>=36)spd=tau;}
        if(gx>161){gx=161;} if(ct[k-1][gx][gc?1:0]){for(int hh=h;hh<2;hh++)nx.insert({gx,gc,gt,tm,hh,fl});}else nx.insert({gx,gc,gt,tm,h,fl}); }
      cur.swap(nx);{int mn=999;for(auto&a:cur)if(a[5]&&a[0])mn=min(mn,a[0]);if(!gmin.count(tau)||mn<gmin[tau])gmin[tau]=mn;}
      if(tau<=35){dlo=dhi=-1;}else{int m=tau-36; int vx=(f==0)?(m+1)/2:(m+1)/2; vx=min(vx+1,25); int vmin=max(0,m/2-1); dlo=max(0,(vmin-(vmin>>4))/16); dhi=(vx+15)/16;}
    } }
  printf("leftmost possible flying goose by cycle frame:");for(auto&e:gmin)if(e.first%6==0||e.first==1)printf(" %d:%d",e.first,e.second);puts("");
  printf("last cycle frame (0 = scoring frame) at which a goose hit can be processed: %d; frames 36 and later: %s\n",lastEvent,spd<0?"never":"POSSIBLE");
}
