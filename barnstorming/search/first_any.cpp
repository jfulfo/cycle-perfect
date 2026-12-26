/* First score without any condition on what follows: is there ANY input that counts a barn at frame T or earlier?
   Relaxed on purpose (each point favours the player): an obstacle blocks only if it does in every animation phase, a barn edge counts
   if any phase touches it. No goose is needed: before the barn a goose hit only lowers the speed from 32 or more to 16.
   Every contact with x 48..58 at height >= 100 counts, whatever the speed. Prints the earliest T. */
#include <vector>
#include <algorithm>
#include <cstdio>
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
using namespace std; typedef unsigned long long U;
int main(int c,char**v){loadrom(v[1]);tables(v[2]);int TT=atoi(v[3]);
  static bool w[126][160],ba[126][184],bo[126][184];
  for(int y=20;y<126;y++){for(int x=0;x<160;x++){int a=1;for(int q=0;q<9;q++)a&=(&TW[y-20][x][0][0])[q];w[y][x]=a;}
    for(int x=0;x<184;x++){int a=1,o=0;for(int q=0;q<3;q++){a&=TB[y-20][x][q];o|=TB[y-20][x][q];}ba[y][x]=a;bo[y][x]=o;}}
  static const int VS[6]={0,5,10,15,20,23};
  /* pos: 0 before the first building, 1..160 windmill x=160-pos, 161.. barn x=344-pos */
  vector<U> cur{(U)125<<19},nx;U tot=0;
  for(int t=1;t<=TT;t++){nx.clear();long good=0;size_t lim=1<<24;
    for(U k:cur){int pos=k&511,fx=k>>9&15,vx=k>>13&63,y=k>>19&127,vi=k>>26&7,fy=k>>29&15;
      if(pos>=286&&344-pos>=48&&y>=100&&bo[y][344-pos]){good++;continue;}
      if(pos>296)continue; /* past x=48: this barn can no longer be counted */
      for(int j=0;j<4;j++)for(int b=0;b<2;b++){if(t==1&&!b)continue;bool mv=j;int nv=vx,ni=vi;
        if(t%2==0){nv=b?min(37,vx+1):vx<24?vx+1:vx>24?vx-1:vx;ni=mv?min(5,vi+1):0;}
        int s=(mv?nv-nv/16:nv)+fx,d=s/16;int p2=pos;if(d){if(pos==0)p2=1;else if(pos<=160)p2=min(161,pos+d);else p2=pos+d;}
        int z=VS[ni]+fy,dy=z/16,ny=y;if(j&2)ny+=dy;if(j&1)ny-=dy;ny=max(20,min(125,ny));
        if(p2>=1&&p2<=160&&w[ny][160-p2])continue; if(p2>=161&&344-p2>=0&&ba[ny][344-p2]&&ny<100)continue; /* knocked: loses 35 frames */
        if(nv<10&&ny<125)ny++; /* the plane sinks while it is this slow */
        int r=TT-1-t;if(16*(286-p2)>37*r+(s&15))continue;
        nx.push_back((U)p2|(U)(s&15)<<9|(U)nv<<13|(U)ny<<19|(U)ni<<26|(U)(z&15)<<29);}
      if(nx.size()>=lim){sort(nx.begin(),nx.end());nx.erase(unique(nx.begin(),nx.end()),nx.end());lim=max((size_t)1<<24,nx.size()*2);}}
    if(good){printf("a barn can be counted at t=%d (%ld states)\n",t,good);return 0;}
    sort(nx.begin(),nx.end());nx.erase(unique(nx.begin(),nx.end()),nx.end());cur.swap(nx);tot+=cur.size();}
  printf("no barn can be counted at t<=%d; %llu states\n",TT,tot);}
