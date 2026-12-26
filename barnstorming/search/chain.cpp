/* Stage 2: exhaustive forward search over the nine knock-back cycles, from every end state of stage 1.
   Layers are absolute frames; within a frame, states are grouped by (barns left, frames since last score).
   All other game variables are functions of that group, so merging on the packed key is exact. */
#include <vector>
#include <algorithm>
#include <map>
#include <set>
#include <string>
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
typedef uint64_t K; using namespace std;
static const int VY[6]={0,5,10,15,20,23}; static int VI[24];
static K pack(const S&s){return (K)s.y|(K)VI[s.vy]<<7|(K)s.vx<<10|(K)s.fx<<16|(K)s.fy<<20|(K)s.pa<<24|(K)s.xb<<26;}
static void put(S&s,K k){s.y=k&127;s.vy=VY[k>>7&7];s.vx=k>>10&63;s.fx=k>>16&15;s.fy=k>>20&15;s.pa=k>>24&3;s.xb=k>>26&255;
  s.x0=(s.xb-0x18)&255;if(s.x0>=0xE0)s.x0-=0x60; if(s.cd!=0x50)s.hit[0]=s.tmr[0]==0?TB[s.y-20][s.xb][s.pa]:0; } /* on the frame after a score the latch is always still set */
static FILE*FS=0; static uint64_t RS=88172645463325252ull; static uint64_t rng(){RS^=RS<<13;RS^=RS>>7;RS^=RS<<17;return RS>>11;}
typedef pair<int,int> G; /* left (BCD), tau */
struct Grp{S tmpl;vector<K> v;};
static vector<map<G,Grp>> L;
static vector<uint8_t> H; static inline int hid(int p,int vx,int fx,int d){return ((p*38+vx)*16+fx)*64+d;}
static void buildH(int last){ /* least frames to the next scoring frame ignoring height; d = xb-58 */
  H.assign(2*38*16*64,255);
  for(int it=1;it<140;it++)for(int p=0;p<2;p++)for(int vx=0;vx<38;vx++)for(int fx=0;fx<16;fx++)for(int d=0;d<64;d++){int id=hid(p,vx,fx,d);if(H[id]!=255)continue;bool ok=false;
    for(int b=0;b<2;b++)for(int v=0;v<2;v++){int nv=vx;if(!p)nv=b?min(37,vx+1):vx<24?vx+1:vx>24?vx-1:vx;int q=nv-(v?nv>>4:0)+fx,dx=q>>4;
      if(d==0){if(it==1&&(last||dx<=1))ok=true;continue;} int n=d-dx; if(n<0){ if(last&&n>=-10&&it==2)ok=true; continue;} if(it>1&&H[hid(p^1,nv,q&15,n)]==it-1)ok=true;}
    if(ok)H[id]=it;}
}
int main(int c,char**v){loadrom(v[1]);tables(v[2]);int LIMIT=atoi(v[4]);const char*out=v[5];
  for(int i=0;i<6;i++)VI[VY[i]]=i;
  vector<uint8_t>H0,H1;buildH(0);H0=H;buildH(1);H1=H;
  L.resize(LIMIT+2); if(getenv("SAMPLE"))FS=fopen(getenv("SAMPLE"),"wb");
  FILE*f=fopen(v[3],"r");char ln[512];map<K,string> dummy;int t0=999;
  while(fgets(ln,sizeof ln,f)){int t,y,vy,fy,fx,vx,xb,pa;if(sscanf(ln,"%d%d%d%d%d%d%d%d",&t,&y,&vy,&fy,&fx,&vx,&xb,&pa)!=8)continue;
    S s;m_init(&s);s.on=1;s.idx=2;s.type=1;s.kst=0xFF;s.f=t+1;s.y=y;s.vy=vy;s.fy=fy;s.fx=fx;s.vx=vx;s.xb=xb;s.pa=pa;s.wa=(t/4)%3;s.cd=0x50;s.left=9;s.hit[0]=1;
    K k=pack(s);Grp&g=L[t][G(9,0)];g.tmpl=s;g.v.push_back(k);t0=min(t0,t);}
  fclose(f);
  struct Fin{int t;K k;int in;};vector<Fin> fins; map<int,set<pair<int,int>>> sc; /* score frame-> (left,fx) */
  map<int,int> bestEnd; map<int,pair<int,K>> bestSt; map<int,int> bestTau;
  size_t tot=0;
  for(int t=t0;t<LIMIT;t++){
    for(auto&ge:L[t]){auto&g=ge.second;sort(g.v.begin(),g.v.end());g.v.erase(unique(g.v.begin(),g.v.end()),g.v.end());g.v.shrink_to_fit();tot+=g.v.size(); if(FS)for(K k:g.v)if(rng()%200==0){S q=g.tmpl;put(q,k);fwrite(&q,sizeof q,1,FS);}
      int left=ge.first.first,tau=ge.first.second;
      map<G,Grp> &nx=L[t+1];Grp*cg=0;G cgk(-1,-1);
      for(K k:g.v){S a=g.tmpl;put(a,k);
        if(left==1&&tau>=1){ /* coast: no input at all from now on */ S q=a;int u=t;while(u<LIMIT){m_logic(&q,0);u++;if(q.fin||(q.tmr[0]==35))break;m_disp(&q);}
          if(q.fin&&(!bestEnd.count(u)||t<bestEnd[u])){bestEnd[u]=t;bestSt[u]=make_pair(t,k);bestTau[u]=tau;} }
        for(int j=0;j<3;j++)for(int b=0;b<2;b++)for(int la=0;la<=(tau==0);la++){int in=j|(b?IB:0)|(la?ILA:0);S s=a;m_logic(&s,in);
          if(tau==0){ if(!(s.tmr[0]==35&&s.kst==2))continue; }
          else if(s.tmr[0]==35)continue; /* a second knock before the next score */
          G ng(s.left,tau+1); if(s.fin){sc[t+1].insert(make_pair(0,s.fx));fins.push_back({t+1,k,in});continue;}
          if(s.left!=left){ if(s.xb<57)continue; ng=G(s.left,0); sc[t+1].insert(make_pair(s.left,s.fx)); }
          m_disp(&s);
          if(ng.second){ if(s.hit[0]&&s.y<100&&!s.tmr[0]&&ng.second>40)continue;
            int need=82*(s.left-1); auto&HH=s.left==1?H1:H0; int d=s.xb-58; if(s.left>1&&d<0)continue; if(d<0)d=0; if(d>63)continue;
            if(s.tmr[0]==0){int h=HH[hid(s.f&1,s.vx,s.fx,d)];if(h==255||t+1+h+need>LIMIT)continue;} else if(t+1+s.tmr[0]+40+need>LIMIT)continue; }
          else if(t+1+82*s.left>LIMIT)continue;
          if(!cg||cgk!=ng){cg=&nx[ng];cgk=ng;if(cg->v.empty())cg->tmpl=s;}
          cg->v.push_back(pack(s)); if(cg->v.size()>(1u<<23)&&__builtin_popcountll(cg->v.size())==1){sort(cg->v.begin(),cg->v.end());cg->v.erase(unique(cg->v.begin(),cg->v.end()),cg->v.end());}
        }}}
  }
  printf("total states %zu\n",tot); if(FS)fclose(FS);
  int last=-1;for(auto&e:sc){printf("score at t=%d (movie %d):",e.first,e.first+1);for(auto&q:e.second)printf(" left%d/fx%d",q.first,q.second);puts("");}
  if(fins.empty()){puts("no finish within limit");return 0;}
  for(auto&e:bestEnd)printf("finish t=%d (movie frame %d) reachable with last joystick input at t=%d (movie frame %d), %d frames after score 9\n",e.first,e.first+1,e.second,e.second+1,bestTau[e.first]);
  /* reconstruct: coast solution for each finish time */
  FILE*fo=fopen(out,"w");
  for(auto&be:bestSt){int F=be.first,t=be.second.first;K cur=be.second.second;G g(1,bestTau[F]);vector<int> in;
    for(int u=t;u>t0;u--){bool ok=false;
      for(auto&ge:L[u-1]){int left=ge.first.first,tau=ge.first.second;if(!((left==g.first&&tau+1==g.second)||(g.second==0&&left==g.first+1)))continue;
        /* prefer inputs without the button and without moving */
        for(int pi=0;pi<12&&!ok;pi++){static const int J[3]={0,2,1};int inn=J[pi%3]|((pi/3)&1?IB:0)|(pi>=6?ILA:0);if(pi>=6&&tau)break;
          for(K k:ge.second.v){S s=ge.second.tmpl;put(s,k);m_logic(&s,inn);if(s.fin||s.left!=g.first)continue;if(tau&&s.tmr[0]==35)continue;if(tau==0&&!(s.tmr[0]==35&&s.kst==2))continue;m_disp(&s);if(pack(s)==cur){in.push_back(inn);cur=k;g=ge.first;ok=true;break;}}}
        if(ok)break;}
      if(!ok){puts("reconstruct failed");break;}}
    S s;m_init(&s);put(s,cur);reverse(in.begin(),in.end());fprintf(fo,"F %d start t=%d y=%d vy=%d fy=%d fx=%d vx=%d pa=%d :",F,t0,s.y,s.vy,s.fy,s.fx,s.vx,s.pa);for(int x:in)fprintf(fo," %d",x);fprintf(fo,"\n");}
  fclose(fo);
}
