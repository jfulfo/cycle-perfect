#include "play.hpp"
#include <map>
#include <algorithm>
#include <set>
#include <thread>
#include <mutex>
// Tyson's health untouched: damage sums at falls, staying up, get-up healths, clock stops, controls. args threads fights seed
static std::mutex mu; typedef std::map<std::string,long> M; static M ev; static long pics=0; static std::map<std::string,std::map<int,long>> H; static int minhit=999,maxhits=0;
static bool ffh(Nes&n,u8 j,std::vector<int>&dm,int&stopact,int&stop53){ n.joy=j; n.fast=true; n.budget=60000; u8 s0=n.s; n.nmi(); while(n.budget>0&&!n.jam){ if(n.s==s0&&(n.pc==0xAF06||n.pc==0xAF08)&&n.ram[0x1f])return true; if(n.pc==0x8505&&n.bank==7&&n.x==9) dm.push_back(n.a); if(n.pc==0x847C&&n.bank==11&&(n.a&1)){stopact=n.ram[0x50];stop53=n.ram[0x53];} n.step(); } return false; }
int main(int c,char**v){ loadrom("../roms/punchout.nes"); Nes base=bellstate(1715); int TH=atoi(v[1]),N=atoi(v[2]); std::vector<std::thread> th; for(int t=0;t<TH;t++) th.emplace_back([&,t]{ G g(atoi(v[3])*100+t); for(int k=0;k<N;k++){ Nes n=base; int sk=8+g()%8; Actor a(g(),4,sk); int god=g()%3; M e; std::map<std::string,std::map<int,long>> h; long pc=0; int sum=0,hits=0; int stand=0; int stopped=0; int lastcf=-1000,cf=0; std::vector<int> dm; int need[3]={96,56,40}; bool after=false; int mh=999;
   for(int i=0;i<9000;i++){ if(god&&n.ram[5]==0&&n.ram[0x391]<0x20&&n.ram[0]==1&&n.ram[0x90]!=0x41&&n.ram[0x50]<0x40) n.ram[0x391]=god==1?0x60:0x40; if(g()%250==0&&n.ram[5]==0&&n.ram[0]==1&&n.ram[0x301]==0&&n.ram[0x398]>12){ int k=std::min<int>(g()%40,n.ram[0x398]-(1+g()%12)); n.ram[0x398]-=k; sum+=k; } u8 pr[2048]; memcpy(pr,n.ram,2048); if(!a.plan(n))break; dm.clear(); int sa=-1,s53=0; if(!ffh(n,a.bt,dm,sa,s53)||n.ram[6]!=1)break; const u8*r=n.ram; pc++; if(pr[0x301]==0&&pr[0x300]==1)cf++;
     if(sa>=0){ char s[60]; snprintf(s,60,"clock stopped by Mac script act %02X place %02X, Tyson act %02X",sa,s53,r[0x90]&0x7f); e[s]++; }
     if((r[0x301]&1)&&r[5]==0&&r[0x3d0]==pr[0x3d0]&&r[0x50]<0x40&&r[0x90]<0x40){ stopped++; } else { if(stopped&&stopped<200)h["length of clock stop without a fall"][stopped]++; stopped=0; }
     int f=pr[0x3d1]; for(int d:dm){ sum+=d; hits++; h["damage of one hit"][d]++; if((pr[0x301]&1))e["hit while the clock stood at the start of the picture"]++; if(cf-lastcf>0&&cf-lastcf<mh)mh=cf-lastcf; lastcf=cf; 
        bool fell=r[0x3d1]>pr[0x3d1]||r[5]==1; if(f<3){ char s[80]; if(fell){ snprintf(s,80,"fall %d, nominal damage sum",f+1); h[s][sum]++; if(sum<need[f]&&r[5]==1)e["FALL WITH LESS DAMAGE THAN THE LIMIT"]++; } else if(sum>=need[f]){ snprintf(s,80,"standing after fall %d with damage sum at or over the limit",f); e[s]++; } } }
     if(r[0x398]>pr[0x398]&&!after&&r[5]==0&&r[0x3d1]==0) h["health won back at one time (first stand)"][r[0x398]-pr[0x398]]++;
     if(r[5]==1&&pr[5]==0){after=true;} if(after&&r[5]==0&&!(r[0x301]&1)&&r[0]==1){ after=false; sum=0; char s[80]; snprintf(s,80,"health after fall %d (Mac had %s)",r[0x3ca],r[0x391]==0x60?"60":"less"); h[s][r[0x398]]++; }
     if(r[0]!=1){ e[r[5]==1||r[0x3ca]==3?"ended by third fall":"ended otherwise"]++; break; } }
   std::lock_guard<std::mutex> l(mu); pics+=pc; for(auto&x:e)ev[x.first]+=x.second; for(auto&x:h)for(auto&y:x.second)H[x.first][y.first]+=y.second; if(mh<minhit)minhit=mh; if(hits>maxhits)maxhits=hits; } }); for(auto&x:th)x.join();
 printf("pictures %ld, most hits in a fight %d, least clock frames between two hits %d\n",pics,maxhits,minhit); for(auto&x:ev)printf(" %s: %ld\n",x.first.c_str(),x.second); for(auto&x:H){ printf(" %s:",x.first.c_str()); for(auto&y:x.second)printf(x.first.find("health a")==0?" %02X(%ld)":" %d(%ld)",y.first,y.second); puts(""); } }
