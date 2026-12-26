// beam START.ram frame TARGET-laps : fastest way of the car alone, exact physics. Per tick and cell (x, angle, speed, skid) only the car furthest ahead lives.
#include "machine.hpp"
#include "car.hpp"
#include <thread>
#include <algorithm>
static double PH=1; struct N; static double phi(const N&);
struct N{Car c; u32 lapy; u32 par; u8 act; bool high;}; // lapy: whole distance in units of the high word
static double LOSS[9801]; static double phi(const N&q){int d=q.c.spd;return q.lapy+(q.c.y&0xffff)/65536.0-(d<9800?PH*LOSS[d<0?0:d]:0);}
static void lossTable(){ // distance lost until top speed again, with the best use of the gear lever (rates from out/straight)
  LOSS[9800]=0; for(int s=9799;s>=0;s--){double r=s<4000?43:s<5500?39:s<7000?27:s<8000?23:s<8700?19:s<9000?14:10; LOSS[s]=LOSS[s+1]+(9800-s)*0.0032/r;} }
static int XB,AB,SB; static const int THR=2;
static u32 cellOf(const Car&c){ int xi=(c.x+0x4c00)/XB, ai=(c.ang+127)/AB, si=c.spd/SB, sl=c.w28-c.rpm, k=(c.skid==0?0:c.skid&2?2:1)+3*(sl>199?1:sl<-199?2:0); return ((xi*(254/AB+1)+ai)*(12000/SB+1)+si)*9+k; }
int main(int n,char**a){ std::string h=getenv("PPROMS")?getenv("PPROMS"):"roms"; static u16 r1[0x4000],r2[0x4000],m[0x1800]; if(!loadRoms(h.c_str(),"poleposa2",r1,r2))return 2; Rules R=rulesFrom(r1);
  if(getenv("PH"))PH=atof(getenv("PH")); int frame=atoi(a[2]); double laps=atof(a[3]); auto E=[](const char*k,int d){const char*v=getenv(k);return v?atoi(v):d;}; XB=E("XB",512);AB=E("AB",3);SB=E("SB",64); int WIN=E("WIN",200),LASTLAP=E("LASTLAP",4),MAXB=E("MAXB",60000); 
  FILE*f=fopen(a[1],"rb"); if(!f)return 2; static u8 b[0x3000]; fseek(f,(long)frame*0x3000,0); if(fread(b,1,0x3000,f)!=0x3000)return 2; for(int i=0;i<0x1800;i++)m[i]=b[2*i]<<8|b[2*i+1];
  N s; memset(&s,0,sizeof s); s.c.load(m); s.high=m[(0x801a-0x8000)/2]&1; lossTable(); s.lapy=0; u16 y0=s.c.y>>16; u32 line=65536-y0; double goalD=line+(laps*65536)-0x4c0; u32 goal=(u32)goalD; fprintf(stderr,"start y %04x x %d spd %d, distance to the automatic finish %u\n",y0,s.c.x,s.c.spd,goal);
  std::vector<N> cur{s},nxt; std::vector<std::vector<u32>> P; std::vector<std::vector<u8>> A; size_t cells=(size_t)((2*0x4c00)/XB+2)*(254/AB+1)*(12000/SB+1)*9;
  static const s8 wheel[]={-10,-6,-3,-1,0,1,3,6,10}; static const int ped[][2]={{7,0},{6,0},{5,0},{3,0},{0,0}}; int NP=5;
  std::vector<std::vector<u32>> best(THR,std::vector<u32>(cells,0)); std::vector<std::vector<N>> out(THR); 
  std::string GL=std::string(",")+(getenv("GE")?getenv("GE"):"")+","; // tick whose lever must equal the one before (MAME samples the lever once per frame)
  for(int t=1;t<20000;t++){ bool GEt=GL.find(","+std::to_string(t)+",")!=std::string::npos; 
    auto work=[&](int th){ auto&o=out[th];o.clear(); auto&B=best[th]; size_t lo=cur.size()*th/THR,hi=cur.size()*(th+1)/THR;
      for(size_t i=lo;i<hi;i++)for(int p=0;p<NP;p++)for(int w=0;w<9;w++)for(int g=0;g<2;g++){ const N&z=cur[i]; if(p==1&&!g)continue; if(p==2&&g&&z.c.spd>5500)continue; if(p==3&&z.c.spd>5500)continue; if(p==4&&!(z.c.skid&2))continue; if(GEt&&(g!=0)!=(z.high!=0))continue; N q=z; q.high=g; 
          int lap=(q.lapy+y0)>>16; u32 yb=q.c.y>>16; q.c.tick(R,wheel[w],ped[p][0],ped[p][1],q.high,false,0,lap>=LASTLAP?3:7); if(q.c.kick<0||q.c.x>0x4c00||q.c.x<-0x4c00)continue; q.lapy+=(u16)((q.c.y>>16)-yb); q.par=i;q.act=p*32+w*2+g; 
          u32 c=cellOf(q.c); u32 e=B[c]; auto better=[&](const N&u,const N&v){return phi(u)>phi(v);};
          if(!e){o.push_back(q);B[c]=o.size();} else if(better(q,o[e-1]))o[e-1]=q; } };
    std::thread T(work,1); work(0); T.join(); nxt.clear();
    { auto&B=best[0]; nxt.swap(out[0]); for(auto&q:out[1]){u32 c=cellOf(q.c);u32 e=B[c]; if(!e){nxt.push_back(q);B[c]=nxt.size();} else if(phi(q)>phi(nxt[e-1]))nxt[e-1]=q; best[1][c]=0;} for(auto&q:nxt)B[cellOf(q.c)]=0; }
    if(nxt.empty()){printf("dead at %d\n",t);return 1;} u32 mx=0; double mp=-1e18; for(auto&q:nxt){mx=std::max(mx,q.lapy);mp=std::max(mp,phi(q));} 
    { size_t k=0; for(auto&q:nxt)if(phi(q)+WIN>=mp)nxt[k++]=q; nxt.resize(k); if((int)k>MAXB){ std::nth_element(nxt.begin(),nxt.begin()+MAXB,nxt.end(),[](const N&u,const N&v){return phi(u)>phi(v);}); nxt.resize(MAXB);} }
    P.emplace_back(nxt.size());A.emplace_back(nxt.size()); for(size_t i=0;i<nxt.size();i++){P.back()[i]=nxt[i].par;A.back()[i]=nxt[i].act;} cur.swap(nxt);
    if(t%400==0)fprintf(stderr,"t %d (%.2f s) laps %.3f cars %zu\n",t,t/40.0,(mx+y0)/65536.0-1,cur.size());
    if(mx>=goal){ int bi=-1; for(size_t i=0;i<cur.size();i++)if(cur[i].lapy>=goal&&(bi<0||cur[i].c.spd>cur[bi].c.spd))bi=i; printf("reached the automatic finish after %d ticks = %.3f s, speed %d x %d\n",t,t/40.0,cur[bi].c.spd,cur[bi].c.x);
      std::vector<u8> acts(t); u32 i=bi; for(int k=t-1;k>=0;k--){acts[k]=A[k][i];i=P[k][i];} N q=s; FILE*o=fopen(a[4],"w"); u32 lastlap=1; int lt=0; for(int k=0;k<t;k++){int w=acts[k]>>1&15,p=acts[k]>>5;q.high=acts[k]&1; int lap=(q.lapy+y0)>>16;u32 yb=q.c.y>>16;q.c.tick(R,wheel[w],ped[p][0],ped[p][1],q.high,false,0,lap>=LASTLAP?3:7);q.lapy+=(u16)((q.c.y>>16)-yb); 
        fprintf(o,"%d %d %d %d %d | %04x %d ang %d eff %d spd %d S %.2f skid %d kick %d\n",k,wheel[w],ped[p][0],ped[p][1],q.high,q.c.y>>16,q.c.x,q.c.ang,q.c.eff,q.c.spd,q.c.S/65536.0,q.c.skid,q.c.kick); u32 L=(q.lapy+y0)>>16; if(L!=lastlap&&L){printf("line %u at %.3f s (%.3f)\n",L,(k+1)/40.0,(k+1-lt)/40.0);lt=k+1;lastlap=L;} } fclose(o); return 0; } }
}
