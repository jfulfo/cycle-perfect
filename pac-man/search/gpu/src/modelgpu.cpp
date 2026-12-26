// The model on the card: every copy compared with model2.h on the processor, then the speed.   usage: modelgpu MOVIE LEVEL COPIES FRAMES
#include "gpu.hpp"
#include "play.h"
#include "conv.h"
struct Out { int n,dead; };
int main(int c,char**v){ setvbuf(stdout,0,_IOLBF,0); o_init(); int L=atoi(v[2]),N=atoi(v[3]),FR=atoi(v[4]),BL=getenv("BLK")?atoi(getenv("BLK")):256; static G b,g[64]; static S s[64]; static Tab T; int fr=1000,ns=0; for(;ns<64;ns++){ G x; if(!o_movie(v[1],fr,L,&fr,&x)) break; if(!ns) b=x; g[ns]=x; if(!toS(x,s[ns])){ ns--; } fr+=37; } printf("level %d: %d start states\n",L,ns); mktab(T,b);
  Gpu q; std::string src=slurp("src/play.h")+slurp("src/kmodel.cu"); q.build(src,{}); void*kc=q.fn("check"),*ks=q.fn("speed"); printf("temperature %d\n",q.temp());
  Dptr dT=q.alloc(sizeof T),dS=q.alloc(sizeof s),dF=q.alloc(sizeof(S)*N),dO=q.alloc(sizeof(Out)*N),dt=q.alloc(64); q.put(dT,&T,sizeof T); q.put(dS,s,sizeof s);
  double t=q.run(kc,N/BL,BL,dT,dS,ns,dF,dO,(u32)4711,FR); std::vector<S> F(N); std::vector<Out> O(N); q.get(F.data(),dF,sizeof(S)*N); q.get(O.data(),dO,sizeof(Out)*N); long tot=0,dead=0; int bad=0; for(int i=0;i<N;i++){ G x=g[i%ns],y; int n; int d=o_play(&x,(4711u+i*2654435761u)|1,FR,&n); toG(F[i],g[i%ns],y); tot+=n; dead+=d; if(n!=O[i].n||d!=O[i].dead||memcmp(&x,&y,sizeof x)){ if(!bad++) printf("DIFFERENT: copy %d: %d/%d frames, dead %d/%d\n",i,n,O[i].n,d,O[i].dead); } }
  printf("%d copies compared with model2.h, all bytes: %d different; %ld frames, %ld ended with a caught Pac-Man; %.3f s on the card\n",N,bad,tot,dead,t);
  for(int M:{16384,65536,131072,262144}){ if(getenv("ONLY")&&atoi(getenv("ONLY"))!=M) continue; q.zero(dt,64); int fr2=100; double z=q.run(ks,M/BL,BL,dT,dS,ns,dt,(u32)99,fr2,600); int want=(int)(fr2*0.35/z)/4*4; if(want<100) want=100; if(want>6000) want=6000; q.zero(dt,64); z=0; for(int k=0;k<4;k++) z+=q.run(ks,M/BL,BL,dT,dS,ns,dt,(u32)(k*7+1),want,600); u64 a[3]; q.get(a,dt,24); printf("%d copies: %.0f M frames/s (%llu frames, %llu plays, launches of %.2f s)\n",M,a[0]/z/1e6,a[0],a[1],z/4); } printf("longest launch %.2f s, highest temperature %d\n",q.maxlaunch,q.maxtemp); }
