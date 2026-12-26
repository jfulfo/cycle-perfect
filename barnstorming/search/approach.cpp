/* Stage 1: exhaustive forward search from the start of play to the first scored barn.
   Exact per-frame rules (model.h), geese left out (they can only be hit; an
   optional "phantom goose" transition adds every speed change a goose could cause).
   A layer is the set of all distinct states after a frame that can still, ignoring height, reach a
   score followed by a backward knock by frame LIMIT. Frame numbers t count from 1 = the start frame. */
#include <vector>
#include <algorithm>
#include <map>
#include <array>
#include <set>
#include <cstdio>
extern "C++" {
#include "model.h"
}
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
typedef uint64_t K; using namespace std;
/* key: y7 vyi3 vx6 fx4 fy4 pa2 pos9 ; pos: 0..159 windmill/none idx1 , 160+: barn xb ; 511: before first spawn */
static const int VY[6]={0,5,10,15,20,23}; static int VI[24];
static int NOPA=0;
static K pack(const S&s){int pos=s.idx==0?511:s.idx==1?s.x0:160+s.xb;return (K)s.y|(K)VI[s.vy]<<7|(K)s.vx<<10|(K)s.fx<<16|(K)s.fy<<20|(K)(NOPA?0:s.pa)<<24|(K)pos<<26;}
static int WA0=0;
static void unpack(K k,int t,S&s){ m_init(&s);s.on=1;s.y=k&127;s.vy=VY[k>>7&7];s.vx=k>>10&63;s.fx=k>>16&15;s.fy=k>>20&15;s.pa=k>>24&3;int pos=k>>26&511;
  s.kst=0xFF; s.f=t+1; /* after frame t the counter reads t+1 */
  s.wa=(WA0+t/4)%3;
  if(pos==511){s.idx=0;}else if(pos<160){s.idx=1;s.x0=pos;}else{s.idx=2;s.type=1;s.xb=pos-160;s.x0=(s.xb-0x18)&255;if(s.x0>=0xE0)s.x0-=0x60;}
  /* hit latch: any contact with the windmill, or with the barn below y=100 before scoring, is pruned, and a legal barn
     contact scores on the very next frame, so the latch is recomputed from the table */
  if(s.type&&TB[s.y-20][s.xb][s.pa])s.hit[0]=1;
}
static int LIMIT; static FILE*FS=0; static unsigned SAMP=400; static uint64_t RS=88172645463325252ull; static uint64_t rng(){RS^=RS<<13;RS^=RS>>7;RS^=RS<<17;return RS>>11;}
/* H[par][vx][fx][pos']: least frames to the scoring frame, ignoring height; pos' = 0..343 distance form */
static vector<uint8_t> H;
/* With phantom geese the table must not assume the plane has to brake by itself: a goose could do it later. So the condition on the
   last move is dropped from the table (it is still required of the actual score), which keeps it a true lower bound: a hit at speed
   16 or more never adds speed, and real geese are launched only after speed 32, so hits below 16 do not occur. */
static int PH=0;
static inline int hid(int par,int vx,int fx,int pos){return ((par*38+vx)*16+fx)*344+pos;}
/* linear pos: 343 = before spawn, 183+1+x0 for idx1 (184..343 -> x0 0..159)... */
static int lin(const S&s){return s.idx==0?0:s.idx==1?1+(159-s.x0):161+(183-s.xb);} /* 0, 1..160, 161..(xb=58 ->286) */
static int adv(int L,int dx){ if(dx==0)return L; if(L==0)return 1; if(L<=160){int x=159-(L-1)-dx; if(x<0)return 161; return 1+(159-x);} return L+dx; }
static const int L58=161+125;
static void buildH(){
  H.assign(2*38*16*344,255);
  /* par = low bit of s.f before the logic of the next frame */
  for(int it=1;it<200;it++){bool ch=false;
   for(int par=0;par<2;par++)for(int vx=0;vx<38;vx++)for(int fx=0;fx<16;fx++)for(int L=0;L<=L58;L++){int id=hid(par,vx,fx,L);if(H[id]!=255)continue;bool ok=false;
     for(int b=0;b<2&&!ok;b++)for(int v=0;v<2&&!ok;v++){int nv=vx;if(!par){if(b)nv=min(37,vx+1);else nv=vx<24?vx+1:vx>24?vx-1:vx;}
       int e=nv-(v?nv>>4:0),q=e+fx,dx=q>>4,nf=q&15;
       if(L==L58){if((dx<=1||PH)&&it==1)ok=true;continue;} /* score frame: contact at 58, must leave x>=57 */
       int n=adv(L,dx); if(n>L58)continue; if(it>1&&H[hid(par^1,nv,nf,n)]==it-1)ok=true; }
     if(ok){H[id]=it;ch=true;}}
   if(!ch&&it>1)break;}
}
int main(int c,char**v){loadrom(v[1]);tables(v[2]);LIMIT=atoi(v[3]);int both=c>4?atoi(v[4]):0;int phantom=c>5?atoi(v[5]):0;PH=phantom;int pa0=c>6?atoi(v[6]):0;WA0=c>7?atoi(v[7]):0;const char*out=c>8?v[8]:0;
  if(getenv("RELAX")){ /* weaker rules: an obstacle blocks only if it does so in every animation phase; a barn edge counts if any phase touches it */
    for(int y=0;y<106;y++){for(int x=0;x<160;x++){int a=1;for(int q=0;q<9;q++)a&=(&TW[y][x][0][0])[q];for(int q=0;q<9;q++)(&TW[y][x][0][0])[q]=a;}
      for(int x=0;x<184;x++){int a=1,o=0;for(int q=0;q<3;q++){a&=TB[y][x][q];o|=TB[y][x][q];}for(int q=0;q<3;q++)TB[y][x][q]=y+20<100?a:o;}} NOPA=1; }
  for(int i=0;i<6;i++)VI[VY[i]]=i; buildH(); if(getenv("SAMPLE"))FS=fopen(getenv("SAMPLE"),"wb");
  /* the start frame */
  vector<vector<K>> layer(LIMIT+2);
  int inputs[8],ni=0;for(int b=0;b<2;b++)for(int j=0;j<(both?4:3);j++)inputs[ni++]=j|(b?IB:0);
  printf("height-free lower bound for the scoring frame: t=%d\n",1+0);
  for(int j=0;j<ni;j++)if(inputs[j]&IB){S s;m_init(&s);s.pa=pa0;s.wa=WA0;s.f=0;m_frame(&s,inputs[j]);layer[1].push_back(pack(s));}
  auto uq=[](vector<K>&a){sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());};uq(layer[1]);
  {S s;unpack(layer[1][0],1,s);printf("  = %d\n",1+H[hid(s.f&1,s.vx,s.fx,lin(s))]);}
  int ygoose=-1;for(int k=0;k<3;k++)for(int y=0;y<106;y++)for(int x=0;x<162;x++)for(int q=0;q<18;q++)if((&TG[k][y][x][0][0][0])[q])ygoose=max(ygoose,y+20);
  printf("largest y at which any goose can be hit: %d\n",ygoose);
  struct Res{K k;int in;};map<int,map<K,pair<K,int>>> res;
  size_t tot=0;
  for(int t=1;t<LIMIT;t++){vector<K>&nx=layer[t+1];size_t lim=1<<24;
    for(K k:layer[t]){S a;unpack(k,t,a);
      for(int i=0;i<ni;i++)for(int g=0;g<=(phantom&&a.y<=ygoose&&a.vx>=16);g++){S s=a; if(g)s.hit[1]=1;
        int l0=s.left; m_logic(&s,inputs[i]);
        if(s.tmr[0])continue; /* knocked: loses at least 20 frames, cannot meet LIMIT */
        if(s.left!=l0){ if(s.xb>=57){m_disp(&s);S q=s;q.wa=0;K kk=pack(s);res[t+1].emplace(kk,make_pair(k,inputs[i]));} continue;}
        s.hit[1]=0; m_disp(&s);
        if(s.hit[0]&&!s.type)continue; if(s.hit[0]&&s.y<100)continue;
        int L=lin(s); if(L>L58)continue; int h=H[hid(s.f&1,s.vx,s.fx,L)]; if(h==255||t+1+h>LIMIT)continue;
        nx.push_back(pack(s));}
      if(nx.size()>=lim){uq(nx);lim=max((size_t)1<<24,nx.size()*2);} }
    uq(nx);nx.shrink_to_fit();tot+=nx.size(); if(FS){for(K k:nx)if(rng()%SAMP==0){S q;unpack(k,t+1,q);fwrite(&q,sizeof q,1,FS);}} if(c<=9)vector<K>().swap(layer[t]); if(t%10==0||t>155)printf("t %d states %zu\n",t+1,nx.size()),fflush(stdout);
  }
  printf("total states %zu\n",tot); if(FS)fclose(FS);
  FILE*fo=out?fopen(out,"w"):0;
  for(auto&r:res){int t=r.first;map<int,int> fx;for(auto&e:r.second){S s;unpack(e.first,t,s);fx[s.fx]++;}
    printf("score at t=%d (movie frame %d): %zu end states; fx:",t,t+1,r.second.size());for(auto&q:fx)printf(" %d(%d)",q.first,q.second);puts("");
    if(fo)for(auto&e:r.second){ S s;unpack(e.first,t,s);
      fprintf(fo,"%d %d %d %d %d %d %d %d %llu %d\n",t,s.y,s.vy,s.fy,s.fx,s.vx,s.xb,s.pa,(unsigned long long)e.second.first,e.second.second);} }
  if(fo)fclose(fo);
  /* reconstruct one witness per (t,fx) if asked */
  if(c>9){ vector<array<int,6>> tg; if(c>10){FILE*ft=fopen(v[10],"r");array<int,6>q;while(fscanf(ft,"%d%d%d%d%d%d",&q[0],&q[1],&q[2],&q[3],&q[4],&q[5])==6)tg.push_back(q);fclose(ft);}
   FILE*fw=fopen(v[9],"w");
   for(auto&r:res){set<int> seen;for(auto&e:r.second){S s;unpack(e.first,r.first,s);if(tg.empty()){if(!seen.insert(s.fx).second)continue;}else{array<int,6>q={s.y,s.vy,s.fy,s.fx,s.vx,s.pa};if(find(tg.begin(),tg.end(),q)==tg.end())continue;}
     vector<int> in;in.push_back(e.second.second);K cur=e.second.first;
     for(int t=r.first-1;t>1;t--){bool f=false;for(K k:layer[t-1]){S a;unpack(k,t-1,a);for(int i=0;i<ni&&!f;i++)for(int g=0;g<=(phantom&&a.y<=ygoose)&&!f;g++){S q=a;if(g)q.hit[1]=1;m_logic(&q,inputs[i]);if(q.tmr[0]||q.left!=a.left)continue;q.hit[1]=0;m_disp(&q);if(pack(q)==cur){in.push_back(inputs[i]|(g?1024:0));cur=k;f=true;}}if(f)break;}if(!f){puts("reconstruct fail");break;}}
     for(int j=0;j<ni;j++)if(inputs[j]&IB){S q;m_init(&q);q.pa=pa0;q.wa=WA0;q.f=0;m_frame(&q,inputs[j]);if(pack(q)==cur){in.push_back(inputs[j]);break;}}
     reverse(in.begin(),in.end());fprintf(fw,"%d %d %d :",r.first,s.fx,s.y);for(int x:in)fprintf(fw," %d",x);fprintf(fw,"\n");}}
   fclose(fw);}
}
