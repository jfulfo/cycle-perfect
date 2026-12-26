// Margin of EVERY frame of a movie, at every level. A frame whose work ends well before the interrupt is safe by its idle time.
// A frame that is still working (or has under 40 idle cycles) is repeated with the picture shifted by -20..20 whole cycles, under the ONE branch rule given
// (brq) and one sprite-copy parity, and the game position 12 frames later must be the same. The worst over both rules, both parities and all dots: tools/scan4.cpp.
// usage: scan ROM in.bin from to threads [align fill brq]
#include "nes.hpp"
#include <vector>
#include <thread>
#include <mutex>
#include <condition_variable>
#include <deque>
#include <algorithm>
typedef long long i64;
struct Job { Nes n; long k0; std::vector<u8> in; long cnt; }; struct Bad { long k; int m,lv; u16 pc; u8 st; int lo,hi,cl; };
static std::mutex M; static std::condition_variable C1,C2; static std::deque<Job*> Q; static bool fin=false; static std::vector<Bad> LOW; static long H[256][22], IDLE[256]; static int minidle[256]; static long FR=0,OV=0;
static void digest(const Nes&n,u8*o){ memcpy(o,n.ram+0x400,200); static const u8 z[]={0x17,0x18,0x19,0x1A,0x62,0x64,0x68,0x70,0x71,0x73,0x74,0x75,0xB1,0xB2,0xBF,0xC0,0xD8,0xD9,0xDA,0xDB}; for(size_t i=0;i<sizeof z;i++) o[200+i]=n.ram[z[i]]; memcpy(o+230,n.ram+0x3F0,14); }
static int shift(const Nes&c,const u8*in,int&zb){ static thread_local Nes q; u8 r[256]={0},d[256]={0}; int best=20;
  auto run=[&](int z,u8*o){ q=c; q.fs+=3*(i64)z; q.set_ev(); q.viol=0; for(int i=0;i<12;i++){ q.frame_run(in[i]); if(q.viol&~V_LATEOAM) return false; } digest(q,o); return true; };
  if(!run(0,r)) return -1; for(int z=1;z<=best;z++) for(int s=-1;s<=1;s+=2) if(!run(s*z,d)||memcmp(r,d,256)){ zb=s*z; return z-1; } return best; }
static void work(){ long h[256][22]={{0}}; long fr=0,ov=0; int mi[256]; for(int&x:mi) x=1<<30; std::vector<Bad> low;
  for(;;){ Job*j; { std::unique_lock<std::mutex> l(M); C1.wait(l,[]{return fin||!Q.empty();}); if(Q.empty()) break; j=Q.front(); Q.pop_front(); C2.notify_all(); }
    Nes n=j->n; static thread_local Nes p; for(long i=0;i<j->cnt;i++){ p=n; // p: start of scanline 240, just before the interrupt that ends the frame
      n.pad=j->in[i]; n.boundary=0; u64 idle=0; bool over=false; int before=n.nmis; // idle time: from the last arrival at the wait loop to the interrupt
      if(Nes::inwait(n.pc)) idle=n.nmi_at==NEVER?1:1; else over=true; u32 l0=n.lag_n; while(!n.boundary){ n.one(); n.skipidle(); } (void)before; if(n.lag_n!=l0) over=true; else over=false;
      fr++; int lv=n.ram[0x64]; bool play=n.ram[0xC0]==4; int sl=1<<20; if(!over) sl=(int)n.slack; if(play&&sl<mi[lv]) mi[lv]=sl; if(!(over||sl<40)||!play) continue; ov++; int zb=0,m=shift(p,&j->in[i],zb); h[lv][m+1]++; if(m<20) low.push_back({j->k0+i,m,lv,n.lag_pc,p.ram[0x68],p.ram[0x70],p.ram[0x71],n.ram[0x56]}); }
    delete j; }
  std::lock_guard<std::mutex> l(M); for(int a=0;a<256;a++){ minidle[a]=std::min(minidle[a],mi[a]); for(int b=0;b<22;b++) H[a][b]+=h[a][b]; } FR+=fr; OV+=ov; LOW.insert(LOW.end(),low.begin(),low.end()); }
int main(int c,char**v){ if(!load_rom(v[1])) return 1; FILE*f=fopen(v[2],"rb"); long A=atol(v[3]),E=atol(v[4]); int T=atoi(v[5]); Nes::brq=c>8?atoi(v[8]):0; for(int&x:minidle) x=1<<30; static Nes n; n.power(c>7?atoi(v[7]):0,c>6?atoi(v[6]):0); fseek(f,0,SEEK_END); long L=ftell(f); fseek(f,0,SEEK_SET); if(E>L-12) E=L-12; std::vector<u8> all(L); if(fread(all.data(),1,L,f)!=(size_t)L) return 1;
  std::vector<std::thread> th; for(int i=0;i<T;i++) th.emplace_back(work); long k=0; while(k<A) n.frame_run(all[k++]);
  while(k<E){ long m=std::min(20000L,E-k); Job*j=new Job; j->n=n; j->k0=k; j->cnt=m; j->in.assign(all.begin()+k,all.begin()+k+m+12); { std::unique_lock<std::mutex> l(M); C2.wait(l,[&]{return Q.size()<(size_t)T*2;}); Q.push_back(j); C1.notify_one(); } for(long i=0;i<m;i++) n.frame_run(all[k++]); }
  { std::lock_guard<std::mutex> l(M); fin=true; C1.notify_all(); } for(auto&t:th) t.join();
  printf("frames %ld, of which still working at the interrupt or nearly so: %ld\n",FR,OV); printf("per level (only levels with such frames): smallest margin, number of frames by margin\n"); long tot[22]={0}; for(int a=0;a<256;a++){ int mn=-9; for(int b=0;b<22;b++){ tot[b]+=H[a][b]; if(H[a][b]&&mn==-9) mn=b-1; } if(mn>-9){ printf(" L%d:%d(",a,mn); long s=0; for(int b=0;b<21;b++) s+=H[a][b]; printf("%ld below 20 of %ld)",s,s+H[a][21]); } } puts("");
  printf("all levels by margin:"); for(int b=0;b<22;b++) if(tot[b]) printf(" %d:%ld",b-1,tot[b]); puts(""); printf("smallest idle time of the finished frames, by level:"); for(int a=0;a<256;a++) if(minidle[a]<3000) printf(" %d:%d",a,minidle[a]); puts("");
  std::sort(LOW.begin(),LOW.end(),[](const Bad&a,const Bad&b){return a.m<b.m||(a.m==b.m&&a.k<b.k);}); for(size_t i=0;i<LOW.size()&&i<60;i++){ auto&b=LOW[i]; printf("margin %d frame %ld level %d lines %02X%02X interrupted at %04X playstate %d lines in the clear %d\n",b.m,b.k,b.lv,b.hi,b.lo,b.pc,b.st,b.cl); } }
