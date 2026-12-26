#include "play.hpp"
#include <map>
#include <set>
#include <thread>
#include <mutex>
#include <algorithm>
#include <functional>
// "model-like" run: in EVERY picture all rules of TABLE.md parts 1 and 2 are applied to the memory, with the fill values of ASSUMPTIONS 11 (or others),
// beside an untouched run with the same buttons and luck. Also: which filled cell is read before it is written, and where.
// args threads seconds seed fill mode : fill 0 = section 11, 1 = all 00 (15=B0), 2 = all FF, 3 = random each picture, 4 = section 11 with 15=00 (wrong), 5 = no fill
typedef const u8* R8;
static u8 bell3[2048]; static bool keep[2048];
static int MA(R8 r){return r[0x50]&0x7f;} static int TA(R8 r){return r[0x90]&0x7f;}
static bool runs(R8 r){return r[0]==1&&r[0x300]==1&&r[0x301]==0&&r[5]==0;}
struct F{ int c; int rule; u8 v; u8 mask; };
static void cells(R8 r,R8 p,std::vector<F>&o,int only){ // which cells are left out here
 auto z=[&](int rule,std::initializer_list<int> l){ if(only>=0&&only!=rule)return; for(int c:l) o.push_back({c,rule,0,0xff}); };
 bool fp=r[5]!=0&&p[5]==0; bool R=runs(r); int M=MA(r),T=TA(r);
 if((r[0x36]&15)&&r[0x36]<0x80&&(R||fp||(r[0]==1&&r[5]==0))) z(25,{0x35,0x37,0x39,0x3a,0x3b,0x3c});
 if(R){
  if(r[0x50]==1&&r[0x51]<0x80&&r[0x53]>=7) z(1,{0x52,0x53,0x56,0x59,0x5b,0x7d,0x7e,0x7f});
  z(100,{0x15});
  if(r[0x90]==1&&r[0x94]==0x5d&&r[0x95]==0x8d&&r[0x9a]==0) z(2,{0x92,0x93,0x96,0x9b,0x9d,0x9e,0x9f});
  z(3,{0x70,0x71,0xb0,0xb1});
  if(!((M>=3&&M<=8)||M==0xd||M==0xe)&&M<0x40) z(4,{0x56});
  if((M>=3&&M<=8)||M==0xe||M==1||M==2||M>=0x10||r[0x50]>=0x80) z(5,{0x5b});
  if(r[0x50]!=7) z(6,{0x6a}); if(r[0x9a]==0) z(7,{0x9b}); z(8,{0x3b0,0x3b1});
  if(r[0x90]>=0x80) z(9,{0x92,0x93,0x94,0x95,0x96,0x9a});
  if(r[0x90]>=0x80||(r[0x94]|r[0x95]<<8)<0x9650) z(10,{0x9d,0x9e,0x9f});
  z(11,{0xbd}); if(r[0x50]>=0x80||r[0x55]<0x9e) z(12,{0x7d,0x7e,0x7f});
  if(r[0x50]>=0x80) z(13,{0x52,0x53,0x54,0x55});
  if(r[0x90]!=1&&r[0xac]<0x80){ z(14,{0x4fe}); if(only<0||only==14) o.push_back({0x4ff,14,0,0x80}); }
  z(15,{0xc0,0xc1,0xc2,0xc3,0xc4,0x3c3,0x3c4}); z(16,{0x39e}); if(r[0xbc]) z(17,{0x328,0x329,0x32a});
  z(19,{0xc5,0xc6,0xc7,0xc8,0xc9,0xca}); z(20,{0x3d2}); if(T!=0x41) z(22,{0x4d0,0x4d1,0x4d2,0x4d3}); if(r[0x343]==0) z(23,{0x344}); z(110,{0x347});
 }
 if(fp){ for(int c=0xd0;c<=0xf0;c++) if(c!=0xef+99) z(101,{c}); if(r[0x50]>=0x80){ z(100,{0x15}); z(102,{0x52,0x53,0x54,0x55,0x56,0x57,0x58,0x59,0x5b,0x6a,0x7d,0x7e,0x7f}); }
  if(r[0x90]>=0x80) z(103,{0x92,0x93,0x94,0x95,0x96,0x97,0x98,0x99,0x9a,0x9b,0x9d,0x9e,0x9f}); if(r[0x60]==0) z(104,{0x61,0x63,0x64,0x66,0x67}); z(105,{0x74,0x75,0x76,0x77}); z(106,{0xb4,0x99}); z(107,{0x321,0x322}); z(109,{0x39,0x3a}); }
}
static u8 fillv(int fill,const F&f,G&g){ int c=f.c; if(fill==5)return 0; if(c==0x15) return fill==4?0:fill==3?0x8c+g()%0x45:0xb0; if(fill==1) return 0; if(fill==2) return 0xff; if(fill==3) return g();
 static thread_local std::vector<std::pair<u8,u8>> dummy; if(f.rule==1){ if(c==0x52)return 0x1e; if(c==0x53)return 0x16; } if(f.rule==2){ if(c==0x92)return 8; if(c==0x93)return 0x16; } if(c==0xb0)return 0x87; if(c==0xb1)return 0xb6; if(c==0x70)return 0x58; if(c==0x347)return 0xff; return 0; }
struct Tk:Hook{ Nes*n; int8_t st[2048]; int rule[2048]; std::map<std::pair<int,int>,std::map<int,long>> rd1; long dum=0; void rd(u16 a,u16 pc,bool d)override{ if(a<0x2000&&st[a&0x7ff]==1){ if(d){dum++;return;} int b=pc>=0x8000&&pc<0xa000?n->bank:0xd; rd1[{rule[a&0x7ff],a&0x7ff}][b<<16|pc]++; } } void wr(u16 a,u8 v,u16 pc)override{ if(a<0x2000) st[a&0x7ff]=0; } };
static bool ign[2048],outc[2048];
static void mkign(){ auto z=[&](int a,int b){for(;a<=b;a++)ign[a]=true;}; z(0x10,0x17);z(0x18,0x1a);z(0x60,0x67);z(0x41,0x46);z(0x69,0x69);z(0x70,0x71);z(0x80,0x82);z(0x9c,0x9c);z(0xa0,0xaa);z(0xaf,0xb3);z(0xd0,0x2ff);z(0x30a,0x30f);z(0x325,0x327);z(0x344,0x346);z(0x349,0x34a);z(0x392,0x396);z(0x399,0x39d);z(0x3e0,0x4cf);z(0x680,0x6bf);z(0x700,0x7ff); }
int main(int c,char**v){ loadrom("../roms/punchout.nes"); int TH=atoi(v[1]),secs=atoi(v[2]),sd=atoi(v[3]),fill=atoi(v[4]); int only=c>5?atoi(v[5]):-1; bool skip2=c>6&&atoi(v[6]); mkign(); for(int q:{0,5,6,0x36,0x37,0x4a,0x4b,0x4c,0x50,0x51,0x54,0x55,0x90,0x91,0x94,0x95,0xaf,0xac,0xba,0xbb,0xbc,0xb5,0xb6,0xb7,0xb8,0xb9,0xcf,0x300,0x301,0x302,0x304,0x305,0x306,0x311,0x323,0x324,0x340,0x342,0x343,0x391,0x398,0x397,0x3c0,0x3c1,0x3c2,0x3c9,0x3ca,0x3cb,0x3d0,0x3d1,0x4fd,0x500,0x5c5}) outc[q]=true; Nes base=bellstate(1720); time_t end=time(0)+secs; std::mutex mu; long pics=0,fights=0,mf=0,tf=0,late=0,diff=0,filled=0,gu=0; std::map<int,long> fc; std::map<int,std::string> ex; std::map<std::pair<int,int>,std::map<int,long>> RD; std::map<int,long> cnt; std::set<int> v15; std::map<int,long> m15; std::map<std::string,long> F9;
 std::vector<std::thread> th; for(int t=0;t<TH;t++) th.emplace_back([&,t]{ G g(sd*1000+t); Tk*k=new Tk; std::map<int,long> cn; while(time(0)<end){ Nes a=base; int sk=g()%4?6:0; Actor ac(g(),sk?4:g()%5,sk); bool god=g()%2; Nes b=a; u8 prev[2048]; memcpy(prev,a.ram,2048); long pc=0,mm=0,tt=0,la=0,fi=0; bool d=false; bool boost=g()%2; std::set<int> s15; int T0=0,M0=0; long gg=0;
   for(int i=0;i<6000;i++){ if(god&&a.ram[5]==0&&a.ram[0]==1&&a.ram[0x391]<0x20&&a.ram[0x391]) a.ram[0x391]=b.ram[0x391]=0x60; if(boost&&g()%500==0&&a.ram[5]==0&&a.ram[0]==1){ if(g()%4)a.ram[0x398]=b.ram[0x398]=1+g()%20; else a.ram[0x391]=b.ram[0x391]=4+g()%40; }
     // same free luck; the comparison memory is a; b gets a's values in cells that the search tries both ways
     ac.plan(a); std::vector<F> o; cells(a.ram,prev,o,only); if(i==0) memset(k->st,0,sizeof k->st); if(a.ram[0x301]==0&&a.ram[0]==1) {s15.insert(a.ram[0x15]);}
     static thread_local std::vector<std::pair<u8,u8>> br; if(a.ram[0x50]==1&&a.ram[0x51]<0x80&&a.ram[0x53]>=7&&runs(a.ram)){ if(br.size()<500)br.push_back({a.ram[0x52],a.ram[0x53]}); else br[g()%500]={a.ram[0x52],a.ram[0x53]}; } std::pair<u8,u8> bp=br.size()?br[g()%br.size()]:std::pair<u8,u8>{0x1e,0x16}; std::vector<F> use; for(auto&f:o){ if(skip2&&(f.rule==2)&&(f.c==0x92||f.c==0x93)) continue; use.push_back(f); } Nes bb=b; if(fill!=5) for(auto&f:use){ u8 nv=fillv(fill,f,g); if(fill>=2&&fill<=3){ if(f.rule==1&&f.c==0x52)nv=bp.first; if(f.rule==1&&f.c==0x53)nv=bp.second; if(f.rule==1&&f.c==0x59)nv=0; if(f.rule==107)continue; if(f.c==0x99) nv=0; }  if(f.rule==104&&b.ram[0x60])continue; bb.ram[f.c]=(b.ram[f.c]&~f.mask)|(nv&f.mask); if(f.mask==0xff||bb.ram[f.c]!=b.ram[f.c]||1){k->st[f.c]=f.mask==0xff?1:0; k->rule[f.c]=f.rule;} fi++; cn[f.rule]++; }
     memcpy(prev,a.ram,2048); b=bb; b.luck=a.luck; b.hk=k; k->n=&b; bool oa=a.ff(ac.bt); bool ob=b.ff(ac.bt); b.hk=0; pc++; if(!oa)break; int w=-1; if(!ob) w=0xfff; else if(memcmp(a.ram,b.ram,2048)){ std::vector<F> nx; cells(a.ram,prev,nx,-1); static thread_local bool lo[2048]; memset(lo,0,sizeof lo); for(auto&f:nx) if(f.mask==0xff) lo[f.c]=true; if(a.ram[0x343]==0) lo[0x347]=true;
       for(int q=0;q<2048;q++) if(a.ram[q]!=b.ram[q]&&!ign[q]&&k->st[q]!=1&&!lo[q]){ if(q==0x4ff&&!((a.ram[q]^b.ram[q])&0x7f)&&a.ram[0x90]!=1) continue; if(outc[q]){ w=q; break; } std::lock_guard<std::mutex> l(mu); int key=0x1000+q; fc[key]++; if(!ex.count(key)){ char s[300]; snprintf(s,300,"(no outcome) cell %03X real %02X / filled %02X; before M%02X T%02X 53=%02X 93=%02X 36=%02X 301=%d 5=%d after M%02X T%02X 9A=%02X 36=%02X 301=%d 5=%d",q,a.ram[q],b.ram[q],prev[0x50],prev[0x90],prev[0x53],prev[0x93],prev[0x36],prev[0x301],prev[5],a.ram[0x50],a.ram[0x90],a.ram[0x9a],a.ram[0x36],a.ram[0x301],a.ram[5]); ex[key]=s; } } }
     if(w>=0){ d=true; std::lock_guard<std::mutex> l(mu); fc[w]++; if(!ex.count(w)){ char s[300]; snprintf(s,300,"OUTCOME cell %03X real %02X / filled %02X; act M%02X T%02X 51=%02X 53=%02X 54=%02X%02X 92=%02X 93=%02X 301=%d 5=%d->%d clock %d:%d%d",w,w<2048?a.ram[w]:0,w<2048?b.ram[w]:0,prev[0x50],prev[0x90],prev[0x51],prev[0x53],prev[0x55],prev[0x54],prev[0x92],prev[0x93],prev[0x301],prev[5],a.ram[5],prev[0x302],prev[0x304],prev[0x305]); ex[w]=s; } b=a; memset(k->st,0,sizeof k->st); diff++; }
     if(a.ram[5]!=0&&prev[5]==0){ {std::lock_guard<std::mutex> l(mu); char q[60]; snprintf(q,60,"%s falls: 99=%02X 97=%02X",a.ram[5]==1?"Tyson":"Mac",a.ram[0x99],a.ram[0x97]); F9[q]++;} if(a.ram[5]==1)tt++; else mm++; } if(a.ram[5]==0&&prev[5]!=0&&a.ram[0]==1)gg++; if(a.ram[0x302]>=1&&a.ram[0x304]>=3)la++; if(a.ram[0]!=1||a.ram[6]!=1)break; }
   std::lock_guard<std::mutex> l(mu); pics+=pc; fights++; mf+=mm; tf+=tt; late+=la; filled+=fi; gu+=gg; v15.insert(s15.begin(),s15.end()); }
  std::lock_guard<std::mutex> l(mu); for(auto&x:k->rd1) for(auto&y:x.second) RD[x.first][y.first]+=y.second; for(auto&x:cn)cnt[x.first]+=x.second; }); for(auto&x:th)x.join();
 printf("fill %d only %d: fights %ld pictures %ld (after 1:30 %ld) falls of Tyson %ld of Mac %ld, got up %ld; cells filled %ld; differences %ld\n",fill,only,fights,pics,late,tf,mf,gu,filled,diff);
 for(auto&x:fc) printf(" %s\n   x%ld\n",ex[x.first].c_str(),x.second);
 printf("filled cells that are read before they are written:\n"); for(auto&x:RD){ printf(" rule %d cell %03X:",x.first.first,x.first.second); for(auto&y:x.second)printf(" %X:%04X(%ld)",y.first>>16,y.first&0xffff,y.second); puts(""); }
 for(auto&x:F9)printf(" %s: %ld\n",x.first.c_str(),x.second); printf("filled per rule:"); for(auto&x:cnt)printf(" %d:%ld",x.first,x.second); printf("\n$15 seen:"); for(int x:v15)printf(" %02X",x); puts(""); }
