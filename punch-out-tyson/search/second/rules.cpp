#include "play.hpp"
#include <map>
#include <atomic>
#include <mutex>
#include <thread>
#include <algorithm>
typedef std::vector<int> V;
static V rg(std::initializer_list<int> l){return V(l);}
static V span(int a,int b){V v;for(;a<=b;a++)v.push_back(a);return v;}
static V operator+(V a,V b){a.insert(a.end(),b.begin(),b.end());return a;}
struct Rule{ std::string name; V cells; std::function<bool(const u8*,const u8*)> cond, wrong; int mode; // 1 donors, 2 arbitrary, 4 bell
  int guard; // 1: stop quietly when the guard differs first ; 2: at a fall of Mac; 3: at a fall of Tyson
  int maskbits; std::atomic<long> hits[2]={{0},{0}}; Rule(std::string a,V b,std::function<bool(const u8*,const u8*)> c_,std::function<bool(const u8*,const u8*)> d,int m,int g_,int k):name(a),cells(b),cond(c_),wrong(d),mode(m),guard(g_),maskbits(k){} Rule(const Rule&o):name(o.name),cells(o.cells),cond(o.cond),wrong(o.wrong),mode(o.mode),guard(o.guard),maskbits(o.maskbits){} Rule&operator=(const Rule&o){name=o.name;cells=o.cells;cond=o.cond;wrong=o.wrong;mode=o.mode;guard=o.guard;maskbits=o.maskbits;return*this;} };
static std::atomic<long> frames{0}; static double DENS=7e-4;
#define C [](const u8*r,const u8*p)->bool
static int MA(const u8*r){return r[0x50]&0x7f;} static int TA(const u8*r){return r[0x90]&0x7f;}
static bool run(const u8*r){return r[0]==1&&r[0x300]==1&&!(r[0x301]&1)&&r[5]==0;}
static bool fallpic(const u8*r,const u8*p){return r[5]!=0&&p[5]==0;}
static bool r4(const u8*r){int a=MA(r);return !((a>=3&&a<=8)||a==0xd||a==0xe)&&a<0x40;}
static bool r5(const u8*r){int a=MA(r);return (a>=3&&a<=8)||a==0xe||a==1||a==2||a>=0x10||r[0x50]>=0x80;}
static std::vector<Rule> R;
static const u8 *bell;
static void mk(){
 auto add=[&](Rule x){R.push_back(x);};
 add({"1",rg({0x15,0x52,0x53,0x56,0x59,0x5b,0x7d,0x7e,0x7f}),C{return run(r)&&r[0x50]==1&&r[0x51]<0x80&&r[0x53]>=7;},C{return run(r)&&r[0x50]>1&&r[0x50]<0x10;},1,0,0});
 add({"1-59",rg({0x59}),C{return run(r)&&r[0x50]==1&&r[0x51]<0x80&&r[0x53]>=7;},C{return run(r)&&r[0x50]>=9&&r[0x50]<=0xd;},3,0,0});
 add({"2",rg({0x92,0x93,0x96,0x9b,0x9d,0x9e,0x9f}),C{return run(r)&&r[0x90]==1&&r[0x94]==0x5d&&r[0x95]==0x8d&&r[0x9a]==0;},C{return run(r)&&r[0x90]>1&&r[0x90]<0x80;},1,1,0});
 add({"3",rg({0x70,0x71,0xb0,0xb1}),C{return run(r);},C{return r[5]==2&&r[0xcf];},3,0,0});
 add({"4",rg({0x56}),C{return run(r)&&r4(r);},C{return run(r)&&!r4(r)&&r[0x50]<0x40;},3,0,0});
 add({"5",rg({0x5b}),C{return run(r)&&r5(r);},C{return run(r)&&!r5(r);},3,0,0});
 add({"6",rg({0x6a}),C{return run(r)&&MA(r)!=7;},C{return run(r)&&r[0x50]==7;},3,0,0});
 add({"n6",rg({0x6a}),C{return run(r)&&r[0x50]==0x87;},C{return run(r)&&r[0x50]==7;},3,0,0});
 add({"n14",rg({0x4fe,0x14ff}),C{return run(r)&&r[0x90]==0x81&&r[0xac]<0x80;},C{return run(r)&&r[0x90]==1;},3,0,0x80});
 add({"7",rg({0x9b}),C{return run(r)&&r[0x9a]==0;},C{return run(r)&&r[0x9a]!=0;},3,0,0});
 add({"8",rg({0x3b0,0x3b1}),C{return run(r);},C{return false;},1,0,0});
 add({"8-3B0",rg({0x3b0}),C{return run(r);},C{return false;},3,0,0});
 add({"8-3B1",rg({0x3b1}),C{return run(r);},C{return r[5]==2;},3,0,0});
 add({"9",rg({0x92,0x93,0x94,0x95,0x96,0x9a}),C{return run(r)&&r[0x90]>=0x80;},C{return run(r)&&r[0x90]<0x80&&r[0x90]>2;},3,0,0});
 add({"10",rg({0x9d,0x9e,0x9f}),C{return run(r)&&(r[0x90]>=0x80||(r[0x94]|r[0x95]<<8)<0x9650);},C{return (r[0x94]|r[0x95]<<8)>=0x9650&&r[0]==1;},3,0,0});
 add({"11",rg({0xbd}),C{return run(r);},C{return false;},3,0,0});
 add({"12",rg({0x7d,0x7e,0x7f}),C{return run(r)&&(r[0x50]>=0x80||r[0x55]<0x9e);},C{return r[0]==1&&r[0x50]<0x80&&r[0x55]==0x9f;},3,0,0});
 add({"13",rg({0x52,0x53,0x54,0x55}),C{return run(r)&&r[0x50]>=0x80;},C{return run(r)&&r[0x50]<0x80&&r[0x50]>1;},3,0,0});
 add({"14",rg({0x4fe,0x14ff}),C{return run(r)&&TA(r)!=1&&r[0xac]<0x80;},C{return run(r)&&TA(r)==1;},3,0,0x80});
 add({"15",rg({0xc0,0xc1,0xc2,0xc3,0xc4,0x3c3,0x3c4}),C{return run(r);},C{return r[5]!=0&&r[0xc1]!=0;},3,0,0});
 add({"16",rg({0x39e}),C{return run(r);},C{return r[5]!=0&&p[5]!=0;},3,0,0});
 add({"17",rg({0x328,0x329,0x32a}),C{return run(r)&&r[0xbc]!=0;},C{return run(r)&&r[0xbc]==0;},3,0,0});
 add({"18",rg({0x8f}),C{return run(r);},C{return false;},3,2,0});
 add({"19",span(0xc5,0xca),C{return run(r);},C{return r[5]!=0&&p[5]!=0&&r[0xc1]!=0;},3,0,0});
 add({"20",rg({0x3d2}),C{return run(r);},C{return false;},3,0,0});
 add({"21",rg({0x3c1,0x5d2}),C{return run(r);},C{return r[5]==2;},3,2,0});
 add({"22",span(0x4d0,0x4d3),C{return run(r)&&TA(r)!=0x41;},C{return r[0]==1&&(r[0x94]|r[0x95]<<8)==0x971b;},3,0,0});
 add({"23",rg({0x344}),C{return run(r)&&r[0x343]==0;},C{return r[0x343]!=0;},3,0,0});
 add({"24",rg({0x3c9,0x3ca}),C{return run(r);},C{return false;},1,3,0});
 add({"25",rg({0x35,0x37,0x39,0x3a,0x3b,0x3c}),C{return r[0]==1&&(r[0x36]&15)&&r[0x36]<0x80;},C{return run(r)&&r[0x36]>=0x80;},3,0,0});
 // falls
 add({"F1",span(0xd0,0xdf)+span(0xe0,0xf0),C{return fallpic(r,p);},C{return r[5]!=0&&p[5]!=0;},3,0,0});
 add({"F1-15",rg({0x15}),C{return fallpic(r,p)&&r[0x50]>=0x80;},C{return false;},3,0,0});
 add({"F2",span(0x52,0x59)+rg({0x5b,0x6a,0x7d,0x7e,0x7f}),C{return fallpic(r,p)&&r[0x50]>=0x80;},C{return r[5]!=0&&r[0x50]<0x80;},3,0,0});
 add({"F3",span(0x92,0x9b)+span(0x9d,0x9f),C{return fallpic(r,p)&&r[0x90]>=0x80;},C{return r[5]!=0&&r[0x90]<0x80;},3,0,0});
 add({"F4",rg({0x61,0x63,0x64,0x66,0x67}),C{return fallpic(r,p)&&r[0x60]==0;},C{return false;},3,0,0});
 add({"F5",rg({0x74,0x75,0x76,0x77}),C{return fallpic(r,p);},C{return run(r)&&r[0x58]>=0x80;},3,0,0});
 add({"F6",rg({0xb4,0x99}),C{return fallpic(r,p);},C{return run(r);},3,0,0});
 add({"F7",rg({0x321,0x322}),C{return fallpic(r,p);},C{return run(r);},3,0,0});
 add({"F8",rg({0x3c9,0x3ca}),C{return fallpic(r,p)&&r[5]==1;},C{return false;},1,3,0});
 add({"F9",rg({0x39,0x3a}),C{return fallpic(r,p);},C{return run(r)&&r[0x36]>=0x80;},3,0,0});
 add({"F10",rg({0x4a}),C{return fallpic(r,p)&&r[0x4a]!=0;},C{return run(r)&&r[0x4a]!=0;},3,0,0});
 static bool keep[2048]; memset(keep,0,sizeof keep);
 static const char*L="0 5 30-32 36-3D 4A-4D 50-56 58-5B 68 6A 6B 70 71 74-77 7D-7F 8E-9B 9D-9F AB AC AF-B1 B4-BD C0-CA CF 300 301 320-324 328-32A 340-344 347 348 390 391 397 398 39E 3B0 3B1 3C0-3C5 3C9-3CB 3D2 3E5 4D0-4D3 4FD-4FF 500-50D 520-52D 560-56D 580-58F 5AF 5B8-5BC 5C5 5D2 "
  "18 1E 60-67 19 1F 1D 302-307 311 D0-DF 6A0-6A7 100-1FF 700-7FF F0-FF 35";
 { std::string s=L; size_t i=0; while(i<s.size()){ size_t j=s.find(' ',i); if(j==s.npos)j=s.size(); std::string t=s.substr(i,j-i); int a=strtol(t.c_str(),0,16),b=a; size_t k=t.find('-'); if(k!=t.npos)b=strtol(t.c_str()+k+1,0,16); if(t.size()) for(;a<=b;a++)keep[a]=true; i=j+1; } }
 V fx; for(int a=0;a<2048;a++) if(!keep[a]) fx.push_back(a);
 add({"S3-fixed",fx,C{return run(r);},C{return false;},4,0,0});
 V fx2=fx; fx2.push_back(0x36);fx2.push_back(0x68); add({"S3-wrong",fx2,C{return false;},C{return run(r)&&r[0x90]>2;},4,0,0});
}
// drawing / sound / scratch cells: a difference there alone is not an outcome
static bool ign[2048];
static void mkign(){ auto z=[&](int a,int b){for(;a<=b;a++)ign[a]=true;}; z(0x10,0x17);z(0x18,0x1a);z(0x60,0x67);z(0x41,0x46);z(0x69,0x69);z(0x70,0x71);z(0x80,0x82);z(0x9c,0x9c);z(0xa0,0xaa);z(0xaf,0xb3);z(0xe0,0x2ff);z(0x30a,0x30f);z(0x325,0x327);z(0x344,0x346);z(0x349,0x34a);z(0x392,0x396);z(0x399,0x39d);z(0x3e0,0x4cf);z(0x680,0x69f);z(0x6b0,0x6bf);z(0x700,0x7ff); }
struct St{ long mf=0,same=0,n=0,d=0,quiet=0,falls=0,late=0; std::map<int,long> first; std::string ex; };
static std::map<std::string,St> S; static std::mutex mu;
static std::map<std::string,std::vector<std::vector<u8>>> don;
int FR=450; long QUOTA=3000;
static void test(const Nes&n0,const Rule&q,bool wrong,int how,G&g,Pilot pl){
  Nes a=n0,b=n0; bool own[2048]; memset(own,0,sizeof own); std::string key=q.name+(wrong?" WRONG":"")+(how==1?" donor":how==2?" arbitrary":" bell");
  std::vector<u8> vals; for(int c:q.cells) vals.push_back(n0.ram[c&0x7ff]); std::vector<u8> d;
  { std::lock_guard<std::mutex> l(mu); if(S[key].n>=QUOTA) return; auto&D=don[q.name+(wrong?"w":"")]; if(D.size()<4000) D.push_back(vals); else D[g()%4000]=vals; if(how==1) d=D[g()%D.size()]; }
  bool ch=false; for(size_t i=0;i<q.cells.size();i++){ int c=q.cells[i]&0x7ff; u8 v= how==1?d[i]: how==4?bell[c]: (g()%4==0?(g()%2?0:0xff):g()); if(q.cells[i]>=0x1000) v=(b.ram[c]&~q.maskbits)|(v&q.maskbits); if(v!=b.ram[c]) ch=true; b.ram[c]=v; own[c]=true; }
  if(!ch){ std::lock_guard<std::mutex> l(mu); S[key].same++; return; } if(q.cells.back()==0x14ff) own[0x4ff]=true;
  u32 seed=g(); G h(seed); Actor ac(seed+1,g()%5,g()%2?5:0); ac.p.b=pl.b; if(ac.skill)ac.p.style=4; bool df=false,quiet=false; int fc=-1,ff=0; int kind=h()%6; int T0=n0.ram[0x3d1],M0=n0.ram[0x3d0]; 
  int F2=q.name[0]=='F'||n0.ram[5]?FR+400:FR; for(int i=0;i<F2;i++){ 
    if(i==5+(int)(seed%60)&&a.ram[5]==0&&a.ram[0]==1){ if(kind==0) a.ram[0x398]=b.ram[0x398]=3; if(kind==1) a.ram[0x391]=b.ram[0x391]=5; }
    ac.plan(a); b.luck=a.luck; u8 bt=ac.bt; if(!a.ff(bt)) break; if(!b.ff(bt)){df=true;fc=0xfff;ff=i;break;}
    if(q.guard==1){ bool o=false; for(int c=0xb4;c<=0xb9;c++) if(a.ram[c]!=b.ram[c])o=true; if(a.ram[0x4ff]!=b.ram[0x4ff])o=true; if(o){quiet=true;break;} }
    if(q.guard==2&&a.ram[5]==2){quiet=true;break;} if(q.guard==3&&a.ram[5]==1&&!(q.name=="F8")){quiet=true;break;}
    if(memcmp(a.ram,b.ram,2048)) for(int c=0;c<2048;c++) if(a.ram[c]!=b.ram[c]&&!ign[c]&&!own[c]&&!(c==0x3d2)){ df=true; fc=c; ff=i; break; }
    if(df)break; if(a.ram[0]!=1&&a.ram[0]!=0xff) break; }
  std::lock_guard<std::mutex> l(mu); St&s=S[key]; s.n++; if(quiet)s.quiet++; if(a.ram[0x3d1]!=T0||n0.ram[5]==1)s.falls++; if(a.ram[0x3d0]!=M0||n0.ram[5]==2)s.mf++; if(n0.ram[0x302]>=1&&n0.ram[0x304]>=3)s.late++; if(df){ s.d++; s.first[fc]++; if(s.ex.empty()){ char t[300]; snprintf(t,300,"ex: act M%02X T%02X clock %d:%d%d after %d pictures cell %03X %02X/%02X",n0.ram[0x50],n0.ram[0x90],n0.ram[0x302],n0.ram[0x304],n0.ram[0x305],ff,fc,fc<0x800?a.ram[fc]:0,fc<0x800?b.ram[fc]:0); s.ex=t; } } }
int main(int c,char**v){ loadrom("../roms/punchout.nes"); int TH=atoi(v[1]); int secs=atoi(v[2]); QUOTA=atol(v[3]); if(c>4)FR=atoi(v[4]); u32 sd=c>5?atoi(v[5]):1; std::string only=c>6?v[6]:"";
 Nes base=bellstate(); mkign(); static u8 bl[2048]; { FILE*f=fopen("local/bell.ram","rb"); if(!f||fread(bl,1,2048,f)!=2048)return 1; fclose(f);} bell=bl; mk(); if(!only.empty()){ std::vector<Rule> K; for(auto&r:R) if(r.name.rfind(only,0)==0) K.push_back(r); R=K; }
 time_t end=time(0)+secs; std::vector<std::thread> th;
 for(int t=0;t<TH;t++) th.emplace_back([&,t]{ G g(sd*1000+t); while(time(0)<end){ Nes n=base; int sk=g()%5<3?8:0; Actor act(g(),sk?4:g()%5,sk); Pilot&p=act.p; bool god=g()%3>0; int len=3000+g()%4000; u8 prev[2048]; memcpy(prev,n.ram,2048); bool boost=g()%2;
    for(int i=0;i<len&&time(0)<end;i++){ if(god&&n.ram[0x391]<0x20&&n.ram[5]==0&&n.ram[0]==1)n.ram[0x391]=0x60; if(boost&&g()%400==0&&n.ram[5]==0&&n.ram[0]==1){ if(g()%4) n.ram[0x398]=1+g()%20; else n.ram[0x391]=4+g()%40; } if(!sk&&g()%700==0)p.style=g()%5;
      if(!act.step(n)) break; if(n.ram[0]!=1&&n.ram[0]!=0xff) break; if(n.ram[6]!=1) break;
      frames++; for(auto&q:R){ for(int w=0;w<2;w++){ bool ok=w?q.wrong(n.ram,prev):q.cond(n.ram,prev); if(!ok) continue; long hh=++q.hits[w]; double pr=q.name[0]=='F'&&!w?(n.ram[5]==1?1:.4):std::min(1.0,DENS*frames/hh); if(g()/4294967296.0>pr) continue; for(int how:{1,2,4}) if(q.mode&how) test(n,q,w,how,g,p); } }
      memcpy(prev,n.ram,2048); } } });
 for(auto&x:th)x.join(); printf("main frames %ld\n",(long)frames);
 for(auto&q:R) for(int w=0;w<2;w++) for(const char*h:{" donor"," arbitrary"," bell"}){ auto it=S.find(q.name+(w?" WRONG":"")+h); if(it==S.end())continue; auto&s=it->second; printf("%-24s same=%ld n=%ld diff=%ld quiet=%ld falls T%ld M%ld after1:30=%ld ",it->first.c_str(),s.same,s.n,s.d,s.quiet,s.falls,s.mf,s.late); int k=0; std::vector<std::pair<long,int>> o; for(auto&f:s.first)o.push_back({-f.second,f.first}); std::sort(o.begin(),o.end()); for(auto&f:o) if(k++<6) printf(" %03X:%ld",f.second,-f.first); printf("  %s\n",s.ex.c_str()); }
}
