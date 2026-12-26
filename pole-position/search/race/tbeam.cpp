// tbeam START.ram frame LAPS OUT : search for the race with traffic, exact rules for the car (car.hpp) and the other cars (traffic.hpp).
// Value of a state = distance + speed value + CW * (cars counted + how near the next ones are). CW in distance units: 314 = 50 points at 5 points a tick.
// TREC=file:frame takes the other cars from another recording, moved as on pole (for estimates only). RND=n changes the random state.
#include "machine.hpp"
#include "car.hpp"
#include "traffic.hpp"
#include <thread>
#include <algorithm>
struct N{Car c; u32 lapy,par; float tv; u8 act; bool high; u16 lt;}; // lt: tick of the last line crossed; 73 ticks later the lever must stay (MAME's lever lag changes there)
static double LOSS[9801]; static int XB,AB,SB,THR; static double CW; static u32 goal;
static int SEED=0; static double NOISE=0; static double phi(const N&q){int d=q.c.spd; double z=0; if(SEED){u32 h=((u32)(q.c.x>>9)*2654435761u^(u32)(q.lapy>>7)*40503u^(u32)SEED*7919u)*2246822519u; z=NOISE*(h>>22)/1024.0;} return z+q.lapy+(q.c.y&0xffff)/65536.0-(d<9800?LOSS[d<0?0:d]:0)+q.tv;}
static double tval(const Traffic&T,u32 lapy){ double s=T.cars,rem=(double)goal-lapy; for(int i=0;i<7;i++){const Slot&q=T.c[i]; if(!(q.on&0x8000))continue; int d=q.ry+60; if(d<0)d=0; if(d>4156)d=4156; if(d>0.45*rem)continue; s+=1-d/4156.0;} return s*CW; }
static u32 cellOf(const Car&c){ int xi=(c.x+0x4c00)/XB, ai=(c.ang+127)/AB, si=c.spd/SB, sl=c.w28-c.rpm, k=(c.skid==0?0:c.skid&2?2:1)+3*(sl>199?1:sl<-199?2:0); return ((xi*(254/AB+1)+ai)*(12000/SB+1)+si)*9+k; }
int main(int n,char**a){ std::string h=getenv("PPROMS")?getenv("PPROMS"):"roms"; static u16 r1[0x4000],r2[0x4000],m[0x1800]; if(!loadRoms(h.c_str(),"poleposa2",r1,r2))return 2; Rules R=rulesFrom(r1); static s8 cv[256]; for(int i=0;i<256;i++)cv[i]=(i&1)?r2[(0x36e0+i)>>1]:r2[(0x36e0+i)>>1]>>8;
  int frame=atoi(a[2]); double laps=atof(a[3]); auto E=[](const char*k,int d){const char*v=getenv(k);return v?atoi(v):d;}; XB=E("XB",1024);AB=E("AB",6);SB=E("SB",64);THR=E("THR",4); int WIN=E("WIN",120),MAXB=E("MAXB",4000),QUAL=E("QUAL",0),LASTLAP=(int)laps,EXTRA=E("EXTRA",80); CW=E("CW",314); int VC=E("VC",1),VS=E("VS",80); /* speed classes for the reserved places */ int LATE=E("LATE",0); /* 640: the second processor still reads second 15 at the tick when the first cars may appear */ int IDLE=E("IDLE",0); // ticks to stand still at the start
 
  auto rd=[&](const char*fn,long k){FILE*f=fopen(fn,"rb"); if(!f)exit(2); static u8 b[0x3000];fseek(f,k*0x3000,0); if(fread(b,1,0x3000,f)!=0x3000)exit(2); fclose(f);for(int i=0;i<0x1800;i++)m[i]=b[2*i]<<8|b[2*i+1];};
  rd(a[1],frame); N s; memset(&s,0,sizeof s); s.c.load(m); s.high=m[(0x801a-0x8000)/2]&1; int cnt0=m[(0x8100-0x8000)/2]; Traffic T0; T0.load(m); int clk0=E("CLK0",0);
  if(const char*tr=getenv("TREC")){ std::string z=tr; size_t c=z.find(':'); u16 y0=s.c.y>>16; rd(z.substr(0,c).c_str(),atoi(z.c_str()+c+1)); T0.load(m); u16 yy=m[0x184/2]; for(int i=0;i<7;i++){T0.acc[i]=0x5400-0x800*i; T0.c[i].y+=(u32)(u16)(y0-yy-0x180+E("GRID",0))<<16;} T0.rank=6; }
  if(!QUAL){T0.cars=0;T0.start=1;T0.slots=4;T0.counting=true;} T0.rnd+=E("RND",0); if(const char*l=getenv("LANE")){int k=1;const char*p=l;while(k<7&&*p){T0.c[k++].x=strtol(p,(char**)&p,10);if(*p==',')p++;}} // LANE=x1,..,x6: lanes of the empty slots, for estimates
 
  for(int s=0;s<9800;s++)LOSS[s]=0; for(int s=9799;s>=0;s--){double r=s<4000?43:s<5500?39:s<7000?27:s<8000?23:s<8700?19:s<9000?14:10; LOSS[s]=LOSS[s+1]+(9800-s)*0.0032/r;}
  u16 y0=s.c.y>>16; goal=(u32)(65536-y0+(laps*65536)-(QUAL?0:0x4c0)); s.tv=tval(T0,0);
  std::vector<N> cur{s},nxt; std::vector<Traffic> tc{T0},tn; std::vector<std::vector<u32>> P; std::vector<std::vector<u8>> A; size_t cells=(size_t)((2*0x4c00)/XB+2)*(254/AB+1)*(12000/SB+1)*9;
  static const s8 wheel[]={-10,-6,-3,-1,0,1,3,6,10}; static const int ped[][2]={{7,0},{6,0},{5,0},{3,0},{0,0}}; int NP=5;
  std::vector<std::vector<u32>> best(THR,std::vector<u32>(cells,0)); std::vector<std::vector<N>> out(THR); std::string GL=std::string(",")+(getenv("GE")?getenv("GE"):"")+",";
  struct CP{int t;std::vector<N> n;std::vector<Traffic> tr;}; std::vector<CP> cps; int deaths=0,lastDeath=0,tries=0,boostUntil=0,boost=1;
  // SEG: ticks fixed per stretch, LOOK: how far every attempt drives beyond that before it is judged, TRY: attempts for each stretch
  int SEG=E("SEG",0),LOOK=E("LOOK",400),TRY=E("TRY",4),SEED0=E("SEED",0),segStart=0,attempt=0,good=0; double segBest=-1e18,CW0=CW; std::vector<N> oN=cur,mN,sN; std::vector<Traffic> oT=tc,mT,sT; std::vector<std::vector<u32>> sP; std::vector<std::vector<u8>> sA;
  struct Set{int seed;double noise,cw;} now{0,0,CW0},win=now; double finV=-1; int finT=0,finI=0,finC=0; std::vector<std::vector<u32>> fP; std::vector<std::vector<u8>> fA;
  if(SEG)cps.push_back({0,cur,tc});
  std::vector<u32> ref; std::vector<int> lag; std::map<int,int> redo; int jumps=0,JUMP=E("JUMP",5),JUMP0=E("JUMP0",20); // ref: distance after each tick of the race without cars (inputs/race5.txt)
  if(!QUAL)if(FILE*f=fopen("inputs/race5.txt","r")){ char l[400]; u32 d=0; int py=y0,k; u32 y; while(fgets(l,400,f))if(sscanf(l,"%d %*d %*d %*d %*d | %x",&k,&y)==2){d+=(u16)(y-py);py=y;ref.push_back(d);} fclose(f); }
  double bestV=-1; int bt=0,bi=0,bcars=0,tEnd=1<<30; int firstDone=0;
  auto lapOf=[&](u32 ly){return (int)((ly+y0)>>16);}; bool from0=y0<0x8000; auto lapNo=[&](u32 ly){return lapOf(ly)+(from0?1:0);};
  auto nextTry=[&](int&t)->bool{ // starts the next attempt, or fixes the stretch and goes on; false: the whole search is over
      static const double wt[]={1,1,0.6,1.5,0.3,2,1,1},no[]={0,6,16,6,30,16,40,60}; attempt++; cps.clear();redo.clear();jumps=0;deaths=0;lastDeath=0;tries=0;boostUntil=0;boost=1; firstDone=0;tEnd=1<<30;bestV=-1;
      if(attempt<TRY||(!good&&attempt<TRY+12)){ cur=oN;tc=oT;P.resize(segStart);A.resize(segStart);t=segStart; now={attempt+SEED0*64+segStart*7,no[attempt%8]*(1+attempt/8),CW0*wt[attempt%8]}; }
      else { if(!good||finV>0)return false; P.resize(segStart);A.resize(segStart);P.insert(P.end(),sP.begin(),sP.end());A.insert(A.end(),sA.begin(),sA.end()); cur=oN=sN;tc=oT=sT; t=segStart=segStart+SEG; attempt=0;good=0;segBest=-1e18; now=win; }
      SEED=now.seed;NOISE=now.noise;CW=now.cw; for(size_t i=0;i<cur.size();i++)cur[i].tv=tval(tc[i],cur[i].lapy); cps.push_back({t,cur,tc}); return true; };
  int T1=1; if(const char*pre=getenv("PRE")){ // PRE=list UPTO=n: take the first n ticks from a finished race and search on from there
    int n=E("UPTO",0),k,a0,a1,a2,a3; FILE*f=fopen(pre,"r"); char l[400]; N q=cur[0]; Traffic T=tc[0]; int m=0; while(m<n&&fgets(l,400,f))if(sscanf(l,"%d %d %d %d %d |",&k,&a0,&a1,&a2,&a3)==5&&k==m){ int w=0,pp=0; for(int i=0;i<9;i++)if((int)wheel[i]==a0)w=i; bool okk=false; for(int i=0;i<NP;i++)if((int)ped[i][0]==a1&&(int)ped[i][1]==a2){pp=i;okk=true;break;} if((int)wheel[w]!=a0||!okk){printf("PRE: input not known at %d\n",m);return 1;}
      m++; u32 yb=q.c.y>>16; u32 ol=q.lapy; q.high=a3; q.c.tick(R,wheel[w],ped[pp][0],ped[pp][1],q.high,QUAL,cnt0+m,QUAL?0:lapNo(q.lapy)>=LASTLAP?3:7); q.lapy+=(u16)((q.c.y>>16)-yb); if((q.lapy+y0)>>16>(ol+y0)>>16&&m>100)q.lt=m;
      if(!QUAL){int L=lapNo(q.lapy); T.slots=L<1?4:3+L>7?7:3+L; T.counting=q.lapy<goal;} T.tick(cv,q.c.y>>16,q.c.x,q.c.v,clk0+(m==LATE?m-1:m)/40); if(T.counting&&(T.hit&1)&&q.c.kick==0)q.c.kick=55; P.push_back({0});A.push_back({(u8)(pp*32+w*2+a3)}); }
    fclose(f); q.par=0; q.tv=tval(T,q.lapy); cur={q};tc={T};oN=cur;oT=tc;segStart=m;T1=m+1; cps.clear(); cps.push_back({m,cur,tc}); fprintf(stderr,"taken over %d ticks, laps %.3f cars %d x %d\n",m,(q.lapy+y0)/65536.0-1,T.cars,q.c.x); }
  for(int t=T1;t<20000;t++){  bool GEt=GL.find(","+std::to_string(t)+",")!=std::string::npos;
    auto work=[&](int th){ auto&o=out[th];o.clear(); auto&B=best[th]; size_t lo=cur.size()*th/THR,hi=cur.size()*(th+1)/THR;
      for(size_t i=lo;i<hi;i++)for(int p=0;p<NP;p++)for(int w=0;w<9;w++)for(int g=0;g<2;g++){ const N&z=cur[i]; if(t<=IDLE){ if(p!=4||w!=4||g)continue; } else { if(p==1&&!g)continue; if(p==2&&g&&z.c.spd>5500)continue; if(p==3&&z.c.spd>5500)continue; if(p==4&&!(z.c.skid&2))continue; } if((GEt||(z.lt&&t==z.lt+73))&&(g!=0)!=(z.high!=0))continue; N q=z; q.high=g;
          u32 yb=q.c.y>>16; q.c.tick(R,wheel[w],ped[p][0],ped[p][1],q.high,QUAL,cnt0+t,QUAL?0:lapNo(q.lapy)>=LASTLAP?3:7); if(q.c.kick<0||q.c.x>0x4c00||q.c.x<-0x4c00)continue; q.lapy+=(u16)((q.c.y>>16)-yb); q.par=i;q.act=p*32+w*2+g; if((q.lapy+y0)>>16>(z.lapy+y0)>>16&&t>100)q.lt=t;
          u32 c=cellOf(q.c); u32 e=B[c]; if(!e){o.push_back(q);B[c]=o.size();} else if(phi(q)>phi(o[e-1]))o[e-1]=q; } };
    { std::vector<std::thread> th; for(int i=1;i<THR;i++)th.emplace_back(work,i); work(0); for(auto&x:th)x.join(); }
    nxt.clear(); { auto&B=best[0]; nxt.swap(out[0]); for(int k=1;k<THR;k++)for(auto&q:out[k]){u32 c=cellOf(q.c);u32 e=B[c]; if(!e){nxt.push_back(q);B[c]=nxt.size();} else if(phi(q)>phi(nxt[e-1]))nxt[e-1]=q; best[k][c]=0;} for(auto&q:nxt)B[cellOf(q.c)]=0; }
    auto backoff=[&](const char*why)->bool{ if(SEG&&tries>=5&&t<=lastDeath+30){ fprintf(stderr,"attempt %d given up at %d\n",attempt,t); return nextTry(t); } if(++deaths>60||cps.empty()){printf("dead at %d (%s)\n",t,why);return false;} // dead end: go back and search wider for a while
      if(t>lastDeath+30){tries=0;} lastDeath=std::max(lastDeath,t); tries++; int want=t-80*tries; while(cps.size()>1&&cps.back().t>want)cps.pop_back(); CP&c=cps.back(); boostUntil=lastDeath+60; boost=1+tries; fprintf(stderr,"dead at %d (%s), back to %d, %d x wider\n",t,why,c.t,boost); cur=c.n;tc=c.tr;P.resize(c.t);A.resize(c.t);t=c.t; return true; };
    if(nxt.empty()){ if(!backoff("off the road"))return 1; continue; }
    int B1=t<boostUntil?MAXB*boost:MAXB, W1=t<boostUntil?WIN*boost:WIN;
    double mp=-1e18; for(auto&q:nxt)mp=std::max(mp,phi(q)); { size_t k=0; for(auto&q:nxt)if(phi(q)+W1+CW*0.5>=mp)nxt[k++]=q; nxt.resize(k);
      if((int)k>B1){ // half the places for the best, the other half shared between 16 strips of the road
        auto gt=[](const N&u,const N&v){return phi(u)>phi(v);}; int H=B1/2; std::nth_element(nxt.begin(),nxt.begin()+H,nxt.end(),gt); int ms=0; for(auto&q:nxt)ms=std::max(ms,(int)q.c.spd); std::vector<std::vector<u32>> bin(16*VC); for(size_t i=H;i<nxt.size();i++)bin[std::min(15,std::max(0,(nxt[i].c.x+0x4c00)*16/0x9800))*VC+std::min(VC-1,(ms-(int)nxt[i].c.spd)/VS)].push_back(i);
        std::vector<N> keep; int share=B1/32/VC; for(auto&v:bin){ if((int)v.size()>share){std::nth_element(v.begin(),v.begin()+share,v.end(),[&](u32 u,u32 w){return phi(nxt[u])>phi(nxt[w]);});v.resize(share);} for(u32 u:v)keep.push_back(nxt[u]); } nxt.resize(H); nxt.insert(nxt.end(),keep.begin(),keep.end()); } }
    tn.resize(nxt.size()); s16 clk=clk0+(t==LATE?t-1:t)/40;
    auto tw=[&](int th){ for(size_t i=nxt.size()*th/THR;i<nxt.size()*(th+1)/THR;i++){ N&q=nxt[i]; Traffic&T=tn[i]; T=tc[q.par]; if(!QUAL){int L=lapNo(q.lapy); T.slots=L<1?4:3+L>7?7:3+L; T.counting=q.lapy<goal;} T.tick(cv,q.c.y>>16,q.c.x,q.c.v,clk); if(T.counting&&(T.hit&1)&&q.c.kick==0)q.c.kick=55; q.tv=(T.hit&6)&&T.counting?-1e9f:(float)tval(T,q.lapy); } };
    { std::vector<std::thread> th; for(int i=1;i<THR;i++)th.emplace_back(tw,i); tw(0); for(auto&x:th)x.join(); }
    { size_t k=0; for(size_t i=0;i<nxt.size();i++)if(nxt[i].tv>-1e8f){ if(k!=i){nxt[k]=nxt[i];tn[k]=tn[i];} k++; } nxt.resize(k);tn.resize(k); } if(nxt.empty()){ if(!backoff("contact"))return 1; continue; }
    if(!ref.empty()&&t%20==0&&!firstDone){ // sudden loss against the car-free race: go back and search wider, at most twice in the same place
      size_t b=0; for(size_t i=1;i<nxt.size();i++)if(phi(nxt[i])>phi(nxt[b]))b=i; int k=std::lower_bound(ref.begin(),ref.end(),nxt[b].lapy)-ref.begin(); lag.resize(20000,0); lag[t]=t-1-k; int from=t-120;
      if(from>=JUMP0&&lag[t]-lag[from]>=JUMP&&redo[t/200]<2&&jumps<40){ redo[t/200]++; jumps++; int want=from-60; while(cps.size()>1&&cps.back().t>want)cps.pop_back(); CP&c=cps.back(); if(c.t<t){ int f=redo[t/200]*2+1; fprintf(stderr,"lost %d ticks at %d, back to %d, %d x wider\n",lag[t]-lag[from],t,c.t,f); boost=f; boostUntil=t+20; cur=c.n;tc=c.tr;P.resize(c.t);A.resize(c.t);t=c.t; continue; } } }
    P.emplace_back(nxt.size());A.emplace_back(nxt.size()); for(size_t i=0;i<nxt.size();i++){P.back()[i]=nxt[i].par;A.back()[i]=nxt[i].act;}
    { size_t k=0; for(size_t i=0;i<nxt.size();i++){ if(nxt[i].lapy>=goal){ int left=244-(t+60)/40; double V=QUAL?-t+nxt[i].c.spd*0.001:50*tn[i].cars+200*left-0.01*t; if(V>bestV||bestV==-1){bestV=V;bt=t;bi=i;bcars=tn[i].cars;} if(!firstDone){firstDone=t;tEnd=t+EXTRA;} } } (void)k; }
    cur.swap(nxt); tc.swap(tn); if(getenv("DBG")&&t>=atoi(getenv("DBG"))&&t%8==0){ int a=1e9,b=-1e9,c=1e9,d=-1e9,e=1e9,f=-1e9; for(auto&q:cur){a=std::min(a,(int)q.c.x);b=std::max(b,(int)q.c.x);c=std::min(c,(int)q.c.spd);d=std::max(d,(int)q.c.spd);e=std::min(e,(int)q.c.eff);f=std::max(f,(int)q.c.eff);} fprintf(stderr,"D t %d n %zu y %04x x %d..%d spd %d..%d eff %d..%d S %.1f",t,cur.size(),(unsigned)(cur[0].c.y>>16),a,b,c,d,e,f,cur[0].c.S/65536.0); for(int k=0;k<7;k++)if(tc[0].c[k].on&0x8000&&tc[0].c[k].ry<900&&tc[0].c[k].ry>-100)fprintf(stderr," [car%d ahead %d x %d]",k,tc[0].c[k].ry,tc[0].c[k].x); fprintf(stderr,"\n"); }
    
    if(SEG&&t==segStart+SEG&&!firstDone){mN=cur;mT=tc;}
    if(SEG&&t==segStart+SEG+LOOK&&!firstDone){ // judge the attempt with the plain weights
      Set k=now; SEED=0;CW=CW0; double v=-1e18; for(size_t i=0;i<cur.size();i++){N q=cur[i];q.tv=tval(tc[i],q.lapy);v=std::max(v,phi(q));} fprintf(stderr,"stretch %d-%d attempt %d value %.1f\n",segStart,segStart+SEG,attempt,v); good++;
      if(v>segBest){segBest=v;win=k;sN=mN;sT=mT;sP.assign(P.begin()+segStart,P.begin()+segStart+SEG);sA.assign(A.begin()+segStart,A.begin()+segStart+SEG);}
      if(!nextTry(t))break; continue; }
 if(t%40==0&&!firstDone){cps.push_back({t,cur,tc}); if(cps.size()>14)cps.erase(cps.begin());} if(firstDone){ size_t k=0; for(size_t i=0;i<cur.size();i++)if(cur[i].lapy<goal)k++; if(!k||t>=tEnd){ if(!SEG)break; fprintf(stderr,"finish attempt %d: %d ticks %d cars value %.2f\n",attempt,bt,bcars,bestV); good++; if(bestV>finV){finV=bestV;finT=bt;finI=bi;finC=bcars;fP.assign(P.begin()+segStart,P.end());fA.assign(A.begin()+segStart,A.end());} if(!nextTry(t))break; continue; } }
    if(t%400==0){int c0=999,c1=0;u32 mx=0;for(size_t i=0;i<cur.size();i++){c0=std::min<int>(c0,tc[i].cars);c1=std::max<int>(c1,tc[i].cars);mx=std::max(mx,cur[i].lapy);}fprintf(stderr,"t %d laps %.3f states %zu cars %d-%d\n",t,(mx+y0)/65536.0-1,cur.size(),c0,c1);}
  }
  if(finV>0){ P.resize(segStart);A.resize(segStart);P.insert(P.end(),fP.begin(),fP.end());A.insert(A.end(),fA.begin(),fA.end()); bt=finT;bi=finI;bcars=finC;firstDone=bt; } SEED=0; CW=CW0;
  if(!firstDone){puts("not finished");return 1;}
  std::vector<u8> acts(bt); u32 i=bi; for(int k=bt-1;k>=0;k--){acts[k]=A[k][i];i=P[k][i];} N q=s; Traffic T=T0; FILE*o=fopen(a[4],"w"); int L0=lapNo(0),kicks=0;
  for(int k=0;k<bt;k++){ int w=acts[k]>>1&15,p=acts[k]>>5;q.high=acts[k]&1; u32 yb=q.c.y>>16;q.c.tick(R,wheel[w],ped[p][0],ped[p][1],q.high,QUAL,cnt0+k+1,QUAL?0:lapNo(q.lapy)>=LASTLAP?3:7);q.lapy+=(u16)((q.c.y>>16)-yb); int L=lapNo(q.lapy); if(!QUAL){T.slots=L<1?4:3+L>7?7:3+L;T.counting=q.lapy<goal;} T.tick(cv,q.c.y>>16,q.c.x,q.c.v,clk0+(k+1==LATE?k:k+1)/40); if(T.counting&&(T.hit&1)&&q.c.kick==0){q.c.kick=55;kicks++;}
    fprintf(o,"%d %d %d %d %d | %04x %d ang %d eff %d spd %d S %.2f skid %d kick %d cars %d\n",k,wheel[w],ped[p][0],ped[p][1],q.high,q.c.y>>16,q.c.x,q.c.ang,q.c.eff,q.c.spd,q.c.S/65536.0,q.c.skid,q.c.kick,T.cars); if(L!=L0){printf(" line %d at %.3f s cars %d;",L,(k+1)/40.0,T.cars);L0=L;} }
  fclose(o); int left=244-(bt+60)/40; if(QUAL)printf(" qualifying lap done after %d ticks, lanes %d %d %d\n",bt,T.c[4].x,T.c[5].x,T.c[6].x); else printf(" CW %.0f finish after %d ticks = %.2f s, cars %d, seconds left %d, slowed by a car behind/near %d times; estimate 54012+%d+%d = %d\n",CW,bt,(bt+60)/40.0,bcars,left,kicks,50*bcars,200*left,54012+50*bcars+200*left); }
