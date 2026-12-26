#include "play.hpp"
#include <map>
#include <set>
#include <thread>
#include <mutex>
// Mac's health: does every value 1..60 give only next states that 60, 30 (Tyson falls) or 1 give too? args threads seconds seed
typedef const u8* R8; static std::mutex mu; static bool ign[2048];
static void mkign(){ auto z=[&](int a,int b){for(;a<=b;a++)ign[a]=true;}; z(0x10,0x1a);z(0x41,0x46);z(0x60,0x67);z(0x69,0x69);z(0x80,0x82);z(0x9c,0x9c);z(0xa0,0xaa);z(0xaf,0xb3);z(0xe0,0x2ff);z(0x30a,0x30f);z(0x325,0x327);z(0x344,0x346);z(0x349,0x34a);z(0x391,0x397);z(0x399,0x39d);z(0x3e0,0x4cf);z(0x680,0x6bf);z(0x700,0x7ff); }
static u64 sig(const Nes&n){ u64 h=1469598103934665603ull; for(int i=0;i<2048;i++) if(!ign[i]){ h^=n.ram[i]+i*257u; h*=1099511628211ull; } return h; }
int main(int c,char**v){ loadrom("../roms/punchout.nes"); int TH=atoi(v[1]),secs=atoi(v[2]),sd=atoi(v[3]); mkign(); Nes base=bellstate(1720); time_t end=time(0)+secs; std::map<std::string,long> ev; std::vector<std::thread> th; for(int t=0;t<TH;t++) th.emplace_back([&,t]{ G g(sd*1000+t); std::map<std::string,long> e; while(time(0)<end){ Nes n=base; int sk=g()%4?6:0; Actor a(g(),sk?4:g()%5,sk); bool god=g()%3; for(int i=0;i<6000&&time(0)<end;i++){ if(god&&n.ram[5]==0&&n.ram[0]==1&&n.ram[0x391]&&n.ram[0x391]<0x20)n.ram[0x391]=0x60; if(g()%300==0&&n.ram[5]==0&&n.ram[0]==1&&g()%3)n.ram[0x398]=1+g()%20;
     a.plan(n); Nes m=n; bool cnt=n.ram[5]!=0; if(!n.ff(a.bt)||n.ram[0]!=1||n.ram[6]!=1)break; std::string k; if(!cnt&&n.ram[5]==1)k="Tyson falls"; else if(!cnt&&(n.ram[0x50]&0x70)==0x10&&(m.ram[0x50]&0x70)!=0x10)k="Mac is hit"; else if(cnt&&g()%40==0)k="during a count"; else if(g()%60==0)k="other"; if(!cnt&&k!="Tyson falls"&&n.ram[0x391]<m.ram[0x391])k="Mac loses health"; if(!cnt&&n.ram[0x391]>m.ram[0x391])k="Mac wins health back"; if(k.empty())continue; e[k+": situations"]++;
     auto run=[&](int h){ Nes q=m; q.ram[0x391]=q.ram[0x392]=h; q.ff(a.bt); return sig(q); }; std::set<u64> S{run(0x60),run(1),run(0x30)}; u64 o=run(0x60); for(int h=1;h<=0x60;h++){ u64 s=run(h); e[k+": values tried"]++; if(!S.count(s))e[k+": OUTCOME NOT COVERED"]++; if(s!=o)e[k+": control, differs from 60 alone"]++; } } } std::lock_guard<std::mutex> l(mu); for(auto&x:e)ev[x.first]+=x.second; }); for(auto&x:th)x.join(); for(auto&x:ev)printf("%s: %ld\n",x.first.c_str(),x.second); }
