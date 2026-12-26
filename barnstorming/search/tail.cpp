/* What can still be counted when the input has ended?  Rules relaxed in the player's favour: the stored fraction, the phases, and any goose
   hit (speed 16 at any moment while high enough) are chosen freely; a touch may be used to count or not.  Heights only change by knocks.
   Part A: from EVERY state at a building 1..LASTIDX: how many more barns can be counted while coasting for ever?
   Part B: ninth barn counted at t9 = 828..831 on the first barn, any stick and any legal switch toggles up to t = END, then nothing. */
#include <vector>
#include <unordered_set>
#include <algorithm>
#include <cstdio>
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
using namespace std; typedef unsigned long long U;
static bool wa_[126][160],wo[126][160],ba[126][184],bo[126][184];
struct Z{int i,x,vx,y,p,A,cd,hit,tmr,k,n;}; /* building, x, speed, height, parity of next frame, switch, cooldown, latch, knock, kind, counted */
static U key(const Z&z){return (U)z.i|(U)z.x<<6|(U)z.vx<<14|(U)z.y<<20|(U)z.p<<27|(U)z.A<<28|(U)z.cd<<29|(U)z.hit<<36|(U)z.tmr<<37|(U)z.k<<43|(U)z.n<<45;}
static Z un(U k){Z z;z.i=k&63;z.x=k>>6&255;z.vx=k>>14&63;z.y=k>>20&127;z.p=k>>27&1;z.A=k>>28&1;z.cd=k>>29&127;z.hit=k>>36&1;z.tmr=k>>37&63;z.k=k>>43&3;z.n=k>>45&3;return z;}
static int GMAX=66; /* geese are only touched at heights up to 65 */
static int kd(int i){return ROM[0xC00+(i&63)];}
/* one frame; stick: vertical move -2..2 px (0 while coasting); held costs speed */
template<class F> static void step(const Z&z0,int dy,bool held,int A,bool btn,F out){
  Z z=z0;z.A=A;bool mill=kd(z.i)&1,barn=kd(z.i)&&!mill;int f=z.p;z.p^=1;if(z.cd)z.cd--;
  int nv=z.vx;if(!f)nv=btn?min(37,nv+1):nv<24?nv+1:nv>24?nv-1:nv;
  auto place=[&](Z q,int d,bool canmove){ int y=q.y;if(canmove)y+=dy;q.y=max(20,min(125,y));
    int x=q.x-d;if(x<0){q.i=(q.i+1)&63;q.hit=0;int k=kd(q.i);x=(k==0||(k&1))?159:183;}q.x=x;
    int k=kd(q.i);bool M=(k&1),B=k&&!M,all=false,any=false;if(M&&x<160){all=wa_[q.y][x];any=wo[q.y][x];}if(B&&x<184){all=ba[q.y][x];any=bo[q.y][x];}
    if(q.hit||all){q.hit=1;out(q);}else{out(q);if(any){q.hit=1;out(q);}} };
  auto fly=[&](Z q,int v){for(int g=0;g<=(z0.y<=GMAX);g++){int w=g?16:v;q.vx=w;int e=held?w-w/16:w;for(int d=e/16;d<=(e+15)/16;d++)place(q,d,q.tmr==0&&z0.tmr==0);} };
  if(z.tmr){int k=z.k,y=z.y;if(k==1){if(f)y+=5;else{y-=1;if(y<100)y+=2;}}else y+=f?4:-5;z.y=max(20,min(125,y));z.tmr--;z.hit=0;
    if(z.tmr==0){held=true;fly(z,k==2?0:4);}else{z.vx=k==2?0:4;place(z,k==2?-1:1,false);}return;}
  if(z.hit){bool kn=mill||(z.x>=12&&z.y<(A?121:100));
    if(kn){z.k=mill?(z.x<32?0:2):z.x>=57?2:z.y<90?0:1;z.hit=0;z.tmr=35;z.vx=z.k==2?0:4;place(z,z.k==2?-1:1,true);return;}
    if(barn&&!z.cd&&z.x>=48){Z q=z;q.cd=80;q.n=min(3,q.n+1);fly(q,nv);} }
  fly(z,nv);
}
int main(int c,char**v){loadrom(v[1]);tables(v[2]);int last=atoi(v[3]),END=c>4?atoi(v[4]):831,VMIN=c>5?atoi(v[5]):17,T9=c>6?atoi(v[6]):828;
  for(int y=20;y<126;y++){for(int x=0;x<160;x++){int a=1,o=0;for(int q=0;q<9;q++){int b=(&TW[y-20][x][0][0])[q];a&=b;o|=b;}wa_[y][x]=a;wo[y][x]=o;}
    for(int x=0;x<184;x++){int a=1,o=0;for(int q=0;q<3;q++){a&=TB[y-20][x][q];o|=TB[y-20][x][q];}ba[y][x]=a;bo[y][x]=o;}}
  auto coast=[&](vector<U> st,int stop,const char*nm){ /* returns max counted */
    unordered_set<U> seen;seen.reserve(1<<22);vector<U> w;for(U k:st)if(seen.insert(k).second)w.push_back(k);int mx=0;Z bad{};int hi=0;
    while(!w.empty()){U k=w.back();w.pop_back();Z z=un(k);if(z.n>mx){mx=z.n;bad=z;if(mx>=stop){printf("%s: %d more, e.g. at building %d x %d y %d vx %d A %d\n",nm,mx,z.i,z.x,z.y,z.vx,z.A);return mx;}}
      hi=max(hi,z.i); if(z.y<=61&&z.tmr==0&&(kd(z.i)&&!(kd(z.i)&1)||!kd(z.i)))continue; /* below every barn's reach for good: 67 is the highest contact */
      step(z,0,false,z.A,false,[&](const Z&q){Z r=q; if(r.i==0)return; U kk=key(r);if(seen.insert(kk).second)w.push_back(kk);});}
    if(nm)printf("%s: at most %d more (%zu states, furthest building %d)\n",nm,mx,seen.size(),hi);return mx;};
  if(last>0){int worst=0;for(int i=1;i<=last;i++){int k=kd(i);bool M=k&1,B=k&&!M;int W=0;
      /* heights are independent while coasting, so take them one at a time to keep the sets small */
      for(int y=20;y<126;y++)for(int A=0;A<2;A++){vector<U> st;for(int x=0;x<(B?184:160);x++)for(int vx=0;vx<38;vx++)for(int p=0;p<2;p++)for(int h=0;h<=(M||B);h++){
          if(h&&x>59)continue; Z z{i,x,vx,y,p,A,0,h,0,0,0};st.push_back(key(z));
          if(vx==0&&x<=95)for(int t=1;t<=35;t++)for(int kk=0;kk<3;kk++){if(kk==2&&x+t>95)continue;z.tmr=t;z.k=kk;z.hit=0;st.push_back(key(z));}}
        W=max(W,coast(st,9,0));}
      printf("building %d (%s): at most %d more barns while coasting\n",i,M?"windmill":B?"barn":"nothing",W);fflush(stdout);worst=max(worst,W);}
    printf("part A worst case: %d\n",worst);}
  /* speed at the ninth score: at least VMIN = 17: a loop flies at least 44 frames from rest, one unit faster every
     second frame; a goose hit sets 16, but only at heights up to 65, and from there it takes more than two frames down to 100 */
  /* part B: state in which the ninth score is processed at frame t9 */
  for(int t9=T9;t9<=END;t9++){ vector<U> st;unordered_set<U> cur;
    for(int x=48;x<=59;x++)for(int y=100;y<126;y++)if(bo[y][x])for(int vx=VMIN;vx<38;vx++)for(int A=0;A<2;A++)for(int ch=0;ch<2;ch++){ /* ch: switch changed in this very frame */
        if(A&&y<121)continue; Z z{2,x,vx,y,t9&1,A,0,1,0,0,0};
        for(int dy=-2;dy<=2;dy++)for(int held=(dy!=0);held<2;held++)for(int b=0;b<2;b++)step(z,dy,held,A,b,[&](const Z&q){if(q.n==1){Z r=q;r.n=0;cur.insert(key(r)|(U)ch<<60);}});}
    for(int t=t9+1;t<=END;t++){unordered_set<U> nx;for(U kk:cur){int ch=kk>>60&1;Z z=un(kk&~(1ull<<60));
        for(int c2=0;c2<=!ch;c2++)for(int dy=-2;dy<=2;dy++)for(int held=(dy!=0);held<2;held++)for(int b=0;b<2;b++)step(z,dy,held,z.A^c2,b,[&](const Z&q){nx.insert(key(q)|(U)c2<<60);});}
      cur.swap(nx);}
    for(U kk:cur)st.push_back(kk&~(1ull<<60)); char nm[80];sprintf(nm,"ninth at t=%d, input ends after t=%d",t9,END);coast(st,1,nm);}
}
