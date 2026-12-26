/* Second, separately written check of "no first score at frame T": own state layout, own arithmetic, crude
   distance pruning only (no backward table), hash-free sort/merge, two layers kept. Shares only the
   collision tables. A run counts as a success if it scores at exactly frame T with x still >= 57 after moving. */
#include <vector>
#include <algorithm>
#include <cstdio>
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
using namespace std; typedef unsigned long long U;
struct Q{int d,q16,vx,y,vyi,fy,pa;}; /* d: whole px still to go to barn x=58; q16: fraction */
int main(int c,char**v){loadrom(v[1]);tables(v[2]);int T=atoi(v[3]);
  static const int VS[6]={0,5,10,15,20,23};
  /* geometry: 0 = not spawned; windmill x 159..0; barn x 183..58.  d = 1+159+1+125 - progress */
  const int D0=1+160+126; /* barn 125..0, 126 unused, windmill 127..286, 287 = before the first spawn */
  auto enc=[](const Q&a){return (U)a.d|(U)a.q16<<9|(U)a.vx<<13|(U)a.y<<19|(U)a.vyi<<26|(U)a.fy<<29|(U)a.pa<<33;};
  auto dec=[](U k){Q a;a.d=k&511;a.q16=k>>9&15;a.vx=k>>13&63;a.y=k>>19&127;a.vyi=k>>26&7;a.fy=k>>29&15;a.pa=k>>33&3;return a;};
  vector<U> cur,nx;Q s={D0,0,0,125,0,0,0};cur.push_back(enc(s));U total=0;long good=0;
  for(int t=1;t<=T;t++){ nx.clear();size_t lim=1<<25;
    for(U k:cur){Q a=dec(k);
      for(int j=0;j<3;j++)for(int b=0;b<2;b++){ if(t==1&&!b)continue; Q n=a; int up=j==1,dn=j==2,mv=j!=0;
        /* the frame counter equals t during frame t */
        if(t%2==0){ n.vx=b?min(37,a.vx+1):a.vx<24?a.vx+1:a.vx>24?a.vx-1:24; n.vyi=mv?min(5,a.vyi+1):0; }
        if(t%2==0&&(b||t%4==0))n.pa=(a.pa+1)%3;
        int speed=mv?n.vx-n.vx/16:n.vx; int sum=speed+a.q16; int px=sum/16; n.q16=sum%16;
        int vs=VS[n.vyi]+a.fy; int py=vs/16;n.fy=vs%16;
        n.y=a.y+(dn?py:0)-(up?py:0); if(n.y<20)n.y=20;if(n.y>125)n.y=125;
        int at58=a.d==0; /* last frame showed the barn at x=58 */
        if(t==T){ if(at58&&a.y>=100&&TB[a.y-20][58][a.pa]&&px<=1){good++;} continue; }
        if(at58)continue; /* touching earlier than T: would be an earlier score, checked with smaller T */
        /* advance with the two "needs a borrow" spawns */
        int d=a.d; if(d==D0){ if(px>0)d=D0-1; } else if(d>126){ int x=d-127; /* windmill x 159..0 */ d=px>x?125:d-px; }
        else d=a.d-px;
        if(d<0)continue; n.d=d;
        if(d>=127&&d<D0){int x=d-127; if(TW[n.y-20][x][n.pa][(t/4)%3])continue;}
        if(d<=125){int xb=d+58; if(TB[n.y-20][xb][n.pa]&&n.y<100)continue;}
        if(n.vx<10&&n.y<125)n.y++; /* the plane sinks while it is this slow (after the picture is drawn) */
        int r=T-1-t; if(d*16>37*r+n.q16+16)continue; /* cannot get there even at top speed */
        nx.push_back(enc(n));}
      if(nx.size()>=lim){sort(nx.begin(),nx.end());nx.erase(unique(nx.begin(),nx.end()),nx.end());lim=max((size_t)1<<25,nx.size()*2);} }
    sort(nx.begin(),nx.end());nx.erase(unique(nx.begin(),nx.end()),nx.end());cur.swap(nx);total+=cur.size();
    if(t%20==0)printf("t %d: %zu\n",t,cur.size()),fflush(stdout);
  }
  printf("T=%d total states %llu, successful scoring transitions %ld\n",T,total,good);}
