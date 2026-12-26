// trafcheck REC FROM TO : one tick of the traffic model from every recorded frame, compared with the next frame
#include "machine.hpp"
#include "traffic.hpp"
int main(int n,char**a){ std::string h=getenv("PPROMS")?getenv("PPROMS"):"roms"; static u16 r1[0x4000],r2[0x4000]; if(!loadRoms(h.c_str(),"poleposa2",r1,r2))return 2; static s8 cv[256]; for(int i=0;i<256;i++)cv[i]=(i&1)?r2[(0x36e0+i)>>1]:r2[(0x36e0+i)>>1]>>8;
  int st=getenv("ST")?atoi(getenv("ST")):8; int mode=n>4?atoi(a[4]):0; FILE*f=fopen(a[1],"rb"); static u8 b[0x3000]; static u16 p[0x1800],q[0x1800]; long good=0,bad=0,shown=0; std::map<std::string,long> H; int f0=atoi(a[2]),f1=atoi(a[3]);
  auto rd=[&](long k,u16*m){fseek(f,k*0x3000,0); if(fread(b,1,0x3000,f)!=0x3000)return false; for(int i=0;i<0x1800;i++)m[i]=b[2*i]<<8|b[2*i+1]; return true;}; if(!rd(f0,p))return 1;
  for(int k=f0;k<f1;k++){ if(!rd(k+1,q))break; auto P=[&](int A){return p[(A-0x8000)>>1];}; auto Q=[&](int A){return q[(A-0x8000)>>1];}; if(P(0x8014)!=st||Q(0x8014)!=st||P(0x8012)!=3){memcpy(p,q,sizeof p);continue;}
    Traffic t,e; t.load(p); e.load(q); t.start=mode&8?P(0x8294):Q(0x8294); u16 A=mode&1?P(0x8184):Q(0x8184); s16 X=mode&2?P(0x8188):Q(0x8188); u16 V=mode&4?P(0x818c):Q(0x818c); t.tick(cv,A,X,V,mode&16?P(0x81f0):Q(0x81f0));
    std::string w; char z[100]; auto C=[&](const char*s,int i,long x,long y){ if(x!=y){sprintf(z," %s%d %ld/%ld",s,i,x,y);w+=z;H[s]++;} };
    for(int i=0;i<7;i++){Slot&u=t.c[i],&v=e.c[i]; if(u.on==0x8003||v.on==0x8003||u.on==2)continue; C("on",i,u.on,v.on);C("y",i,u.y,v.y);C("s",i,u.s,v.s);C("x",i,u.x,v.x);C("ry",i,u.ry,v.ry);C("rx",i,u.rx,v.rx);C("side",i,u.side,v.side);C("push",i,u.push,v.push);C("tgt",i,u.tgt,v.tgt);}
    C("rnd",0,t.rnd,e.rnd);C("cnt",0,t.cnt,e.cnt);C("cars",0,t.cars,e.cars);C("wait",0,t.wait2,e.wait2);
    if(w.empty())good++; else{bad++; if(shown++<6)printf("frame %d v %d clk %d:%s\n",k,V,P(0x81f0),w.substr(0,400).c_str());} memcpy(p,q,sizeof p); }
  printf("mode %d good %ld bad %ld:",mode,good,bad); for(auto&x:H)printf(" %s %ld",x.first.c_str(),x.second); puts(""); }
