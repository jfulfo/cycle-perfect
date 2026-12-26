// hstat MOVIE:LEVEL CAP MAXF SEED [MAXEN]: a fair random sample of the tree of plays by the rule. For blocks of 100 frames: the size of the tree, the share of positions in which all four ghosts choose in the first half-frame, how many pixel steps the ghosts make there,
// by energizers and ghosts eaten so far; and the frames in which it happens most.
#include <stdio.h>
#include <stdlib.h>
#include <string>
#include <vector>
#include <map>
#include <algorithm>
#include "play.h"
#include "conv.h"
#include "hrule.h"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); }
static u8 J4[4]={4,8,2,1}; static Tab T; static S st; struct N{ S s; Hs h; u8 en,ea; };
int main(int c,char**v){ o_init(); setbuf(stdout,0); std::string mv=v[1]; size_t p=mv.rfind(':'); int L=atoi(mv.c_str()+p+1); mv.resize(p); G g; static u8 buf[400000]; if(o_seed(mv.c_str(),L,&g,buf,400000)<0||!toS(g,st)) return 1; mktab(T,g); size_t CAP=atol(v[2]); int MF=atoi(v[3]),ME=c>5?atoi(v[5]):4; std::vector<N> A(1),B; memset(&A[0],0,sizeof(N)); A[0].s=st; h_init(st,A[0].h); double scale=1; u32 r=atoi(v[4])*7919+1; std::map<std::pair<int,int>,long> pos; std::map<std::vector<int>,double> fr; std::map<std::pair<int,int>,std::map<int,long>> mvh; double all[100][5][5]={{{0}}},hit[100][5][5]={{{0}}};
  for(int f=0;f<MF&&!A.empty();f++){ B.clear(); for(auto&n:A){ int o[4],k; N x=n; int m=h_opts(x.s,&T,x.h,o,k); for(int i=0;i<m;i++){ N y=x; if(m>1) y.h.want=o[i]; Ev e; if(step(y.s,&T,J4[y.h.want],e)||y.s.dots>=244) continue; if(e.en) y.en++; if(e.eat&&y.ea<16) y.ea++; if(y.en>ME) continue; int E=std::min<int>(y.en,4),q=std::min<int>(y.ea,4); all[f/100][E][q]++; if(e.t0==15&&!y.s.a6){ hit[f/100][E][q]++; fr[{(f+1)/1,E,q,e.mv}]++; } B.push_back(y); } } A.swap(B); if(A.size()>CAP*1.3){ size_t w=A.size(); for(size_t i=0;i<CAP;i++) std::swap(A[i],A[i+rnd(r)%(w-i)]); A.resize(CAP); scale*=(double)w/CAP; } if(f%100==99) printf("frame %d tree %.2g kept %zu\n",f+1,scale*A.size(),A.size()); }
  for(int b=0;b*100<MF;b++) for(int E=0;E<5;E++) for(int q=0;q<5;q++) if(hit[b][E][q]>0) printf("frames %d-%d, energizers %d, ghosts eaten %d%s: %.3g position-frames, all choose %.0f (1 in %.0f)\n",b*100,b*100+99,E,q,q==4?"+":"",all[b][E][q],hit[b][E][q],all[b][E][q]/hit[b][E][q]);
  std::vector<std::pair<double,std::vector<int>>> w; for(auto&z:fr) if(z.first[0]%6==0) w.push_back({z.second,z.first}); std::sort(w.rbegin(),w.rend()); printf("frames 0 mod 6, most frequent (frame/energizers/ghosts eaten/ghost steps: count)\n"); for(size_t i=0;i<w.size()&&i<60;i++) printf(" %d/%d/%d/%d:%.0f",w[i].second[0],w[i].second[1],w[i].second[2],w[i].second[3],w[i].first); puts(""); }
