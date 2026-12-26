#include "play.hpp"
#include <map>
#include <atomic>
#include <set>
#include <thread>
#include <mutex>
#include <algorithm>
// attack on the claim: beam search on the real game (own emulator), luck free, buttons free. goal: third fall of Tyson at clock frame <= 2382
static std::map<int,std::vector<std::vector<u8>>> Lib;
static void mklib(){ FILE*f=fopen("local/movie.txt","rb"); std::string s; char bf[65536]; size_t k; while((k=fread(bf,1,65536,f))>0)s.append(bf,k); fclose(f); std::vector<u8> in; size_t i=0; while((i=s.find("\n|",i))!=s.npos){ i++; std::string l=s.substr(i,14); u8 b=0; const u8 kk[8]={8,4,2,1,0x10,0x20,0x40,0x80}; for(int j=0;j<8;j++) if(l[4+j]!='.') b|=kk[j]; in.push_back(b);} 
 static Nes n; n.power(); int cur=0; std::vector<u8> q; for(size_t j=0;j<in.size();j++){ u8 p=n.ram[0x90]; n.runframe(in[j]); if(j<59000||n.ram[1]!=0xd) continue; u8 T=n.ram[0x90]; if(cur) q.push_back(in[j]); bool att=T==0x15||T==0x17||T==0x1c||T==0x1d; bool st=T>=0x91&&T<=0x94&&p!=T; if(st) att=true; if((att&&p!=T)||n.ram[5]){ if(cur&&q.size()>12) Lib[cur].push_back(q); q.clear(); cur=(att&&p!=T)?T:0; } }
 for(auto&x:Lib) printf("movie patterns for act %02X: %zu\n",x.first,x.second.size()); }
struct LP{ std::vector<u8> q; size_t i=0; u8 pT=0; Pilot base; int alt=0; bool noted=false;
 u8 next(const Nes&n,G&g){ const u8*r=n.ram; if(r[5]||r[0xcf]||r[0x50]==0x41){ q.clear(); return base.next(n,g); } u8 T=r[0x90]; bool att=T==0x15||T==0x17||T==0x1c||T==0x1d||(T>=0x91&&T<=0x94); if(att&&(pT!=T)){ auto&L=Lib[T]; if(L.size()){ q=L[g()%L.size()]; i=0; int m=g()%2?0:g()%4; for(int k=0;k<m;k++){ size_t a=g()%(q.size()); int op=g()%4; if(op==0) q.insert(q.begin()+a,q[a]); else if(op==1) q.erase(q.begin()+a); else if(op==2){ size_t b=a+1+g()%4; u8 v=g()%4?0:(u8)(1<<(g()%8)); for(;a<b&&a<q.size();a++)q[a]=v; } else { size_t b=std::min(q.size()-1,a+3); q[a]=q[b]; } } } } pT=T; if(i<q.size()) return q[i++]; base.style=4; return base.next(n,g); } };
struct Nd{ Nes n; LP lp; int cf; int dmg; int falls; };
static u64 key(const Nes&n){ u64 h=7; static const int cl[]={0x36,0x37,0x39,0x3a,0x3b,0x4b,0x4c,0x50,0x53,0x54,0x55,0x90,0x93,0x94,0x95,0x391,0x398,0xbc,0x324,0x328,0x4ff,0x500,0x3c9,0x3c1}; for(int c:cl){h=(h^n.ram[c])*1099511628211ull;} return h; }
int main(int c,char**v){ loadrom("../roms/punchout.nes"); int TH=atoi(v[1]); int W=atoi(v[2]); int RO=atoi(v[3]); u32 sd=atoi(v[4]); int stopcf=c>5?atoi(v[5]):3000; Nes base=bellstate(1716); base.luck=1; mklib();
 // buckets by progress = total damage points (falls included): order by damage
 std::map<int,std::vector<Nd>> B; { Nd z{base,LP(),0,0,0}; if(base.ram[0x300]!=1) printf("start?\n"); B[0].push_back(z); }
 std::mutex mu; int best=99999; int MINR=c>7?atoi(v[7]):3000; int SL=c>6?atoi(v[6]):12; std::map<int,int> firstcf;
 // progress p = falls*200 + (health lost since last standing)
 for(int p=0;p<800;p++){ auto it=B.find(p); if(it==B.end()) continue; auto&L=it->second; std::sort(L.begin(),L.end(),[](const Nd&a,const Nd&b){return a.cf<b.cf;}); int hb=99999; for(auto&x:firstcf) if(x.first>p) hb=std::min(hb,x.second); if(L[0].cf>hb+SL){ B.erase(p); continue; } std::vector<Nd> K; std::map<u64,int> seen; for(auto&d:L){ if(d.cf>hb+SL) break; if((int)K.size()>=W) break; if(seen[key(d.n)]++) continue; K.push_back(d); } L.clear(); L.shrink_to_fit();
  printf("progress falls %d lost %d: states %zu earliest frame %d latest kept %d\n",p/200,p%200,K.size(),K[0].cf,K.back().cf); fflush(stdout);
  std::atomic<int> nx{0}; std::vector<std::thread> th; for(int t=0;t<TH;t++) th.emplace_back([&,t]{ G g(sd*1000003+p*101+t); for(;;){ int k=nx++; if(k>=std::max((int)K.size()*RO,MINR)) break; const Nd&d=K[k%K.size()]; Nes n=d.n; int cf=d.cf; LP lp=d.lp; if(g()%8==0&&lp.i<lp.q.size()){ size_t rest=lp.q.size()-lp.i; size_t a=lp.i+g()%rest; if(g()%2) lp.q.insert(lp.q.begin()+a,lp.q[a]); else lp.q.erase(lp.q.begin()+a); } int f0=d.falls; bool cnt=false; int h0=n.ram[0x398]; for(int i=0;i<1500;i++){ u8 s1=n.ram[0x301],s3=n.ram[0x300]; n.luck=g()|1; if(!n.ff(lp.next(n,g)))break; if(s1==0&&s3==1)cf++; if(n.ram[0]!=1&&n.ram[0x3d1]<3)break; if(cf>d.cf+170||cf>stopcf) break; int f=n.ram[0x3d1]; if(n.ram[0x3d0]) break;
      if(f==3){ std::lock_guard<std::mutex> l(mu); if(cf<best){best=cf; printf("  THIRD FALL at clock frame %d digits %d:%d%d.%02d\n",cf,n.ram[0x302],n.ram[0x304],n.ram[0x305],n.ram[0x306]);} break; }
      if(f>f0){ if(!cnt)cnt=true; if(n.ram[0]==1&&n.ram[0x301]==0&&n.ram[5]==0&&n.ram[0x398]>0){ int max=f==1?0x38:0x28; int lost=0; if(n.ram[0x398]!=max) break; std::lock_guard<std::mutex> l(mu); int pp=f*200+lost; if(!firstcf.count(pp)||firstcf[pp]>cf) firstcf[pp]=cf; B[pp].push_back(Nd{n,lp,cf,0,f}); break; } continue; }
      if(n.ram[0x398]<h0){ int full=f0==0?0x60:f0==1?0x38:0x28; int lost=full-n.ram[0x398]; std::lock_guard<std::mutex> l(mu); int pp=f0*200+lost; if(!firstcf.count(pp)||firstcf[pp]>cf) firstcf[pp]=cf; auto&V=B[pp]; if((int)V.size()<W*40) V.push_back(Nd{n,lp,cf,0,f0}); else { size_t j=g()%V.size(); if(V[j].cf>cf) V[j]=Nd{n,lp,cf,0,f0}; } break; } if(n.ram[0x398]>h0) break; } } }); for(auto&x:th)x.join(); B.erase(p); }
 printf("best %d\n",best); }
