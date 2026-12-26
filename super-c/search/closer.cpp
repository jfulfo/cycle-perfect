// closer ROM SEED SECONDS OUT HIT... : from real hits; searches pad frames from tame state to tame state
// until JMP $00Fx stands at $F9 behind the pads (closed loop, no wild passes any more)
#include "chain.hpp"
#include <chrono>
static u64 R=88172645463325252ull;
static inline u32 rnd(){ R^=R<<13; R^=R>>7; R^=R<<17; return (u32)(R>>16); }
struct T{ Run r; int hit; int st; vector<pair<u8,u8>> P; };
static bool tg(u8 v){ return v>=0xF1&&v<=0xF7; }
static int stage(Nes&n){
  bool f=tg(n.ram[0xFA])&&n.ram[0xFB]==0;
  if(f&&n.ram[0xF9]==0x4C) return 5;
  if(f&&(n.x==0x4C||n.y==0x4C)) return 4;
  if(f) return 3;
  if(tg(n.x)||tg(n.y)) return 2;
  return 1;
}
int main(int c,char**v){
  load_rom(v[1]); R^=(u64)atoi(v[2])*0x9E3779B97F4A7C15ull; for(int i=0;i<9;i++) rnd();
  double TM=atof(v[3]); string out=v[4];
  auto t0=chrono::steady_clock::now();
  auto el=[&]{ return chrono::duration<double>(chrono::steady_clock::now()-t0).count(); };
  vector<vector<u8>> in(c); vector<int> len(c); static vector<T> pool[6]; static Run b;
  for(int q=5;q<c;q++){
    if(!loadhit(v[q],b,in[q],len[q])) continue;
    for(int m=0;m<2;m++){
      T t; memcpy((void*)&t.r.n,(void*)&b.n,sizeof(Nes)); Run&r=t.r;
      r.n.pad=0x4C; r.n.pad2=0xF3; r.L.push_back({0x4C,0xF3});
      if(r.toboundary()&&r.step(0x4C,0xF3)&&(m==0||r.step(0x4C,0xF3))&&r.n.pc==0xF3&&r.n.ram[0xF5]==0){
        t.hit=q; t.st=1; t.P.push_back({0x4C,0xF3}); pool[1].push_back(t);
      }
    }
  }
  printf("tame starts %zu\n",pool[1].size()); if(pool[1].empty()) return 0;
  static T w; long tr=0,cnt[6]={0}; int done=0; double lp=0;
  while(el()<TM&&done<8){
    int s=rnd()%4+1; while(s>1&&pool[s].empty()) s--;
    w=pool[s][rnd()%pool[s].size()]; w.r.dead=false; tr++;
    Run&r=w.r; Nes&n=r.n;
    auto go=[&](u8 x,u8 y){ w.P.push_back({x,y}); return r.step(x,y); };
    u8 F[]={0xF3,0xF1,0xF5,0xF3}; bool ok; int o=rnd()%10;
    if(s==4&&n.x==0x4C) ok=go(0x86,0xF9);
    else if(s==4&&n.y==0x4C) ok=go(0x84,0xF9);
    else if(s==3) ok= o<5? go(0xA2,0x4C): o<7? go(0xA0,0x4C): go(rnd()&0xEF,rnd());
    else if(s==2&&tg(n.x)&&o<9) ok=go(0x86,0xFA);
    else if(s==2&&tg(n.y)&&o<9) ok=go(0x84,0xFA);
    else ok= o<5? go(0xA2,F[rnd()&3]): o<7? go(0xA0,F[rnd()&3]): go(rnd()&0xEF,rnd());
    if(!ok) continue;
    if(stage(n)==5&&n.pc>=0xF1&&n.pc<=0xF9){
      cnt[5]++; done++; char fn2[200]; sprintf(fn2,"%s_closed%d.inp",out.c_str(),done);
      saveinp(fn2,in[w.hit],len[w.hit],r.L,0);
      printf("CLOSED at %.0f s: %s from %s, %zu frames after the hit, pads",el(),fn2,v[w.hit],r.L.size());
      for(auto&z:w.P) printf(" %02X/%02X",z.first,z.second);
      puts(""); fflush(stdout); continue;
    }
    int ex=rnd()%2; for(int k=0;k<ex&&ok;k++) ok=go(rnd()&0xEF,rnd());
    if(ok) ok=go(0x4C|(rnd()&rnd()&0xEF),rnd());
    if(ok) ok=go(0x4C,0xF3);
    if(!ok||n.pc!=0xF3||n.ram[0xF5]!=0||n.ram[0x18]!=4||n.ram[0x38]!=3) continue;
    int z=stage(n); if(z==5) z=4;
    cnt[z]++; w.st=z;
    if(pool[z].size()<400) pool[z].push_back(w); else pool[z][rnd()%pool[z].size()]=w;
    if(el()-lp>30){
      lp=el(); printf("%.0f s tries %ld tame %ld, reg ready %ld, target stored %ld, ready to close %ld, closed %ld\n",lp,tr,cnt[1],cnt[2],cnt[3],cnt[4],cnt[5]); fflush(stdout);
    }
  }
  printf("end %.0f s tries %ld tame %ld reg %ld stored %ld ready %ld closed %ld\n",el(),tr,cnt[1],cnt[2],cnt[3],cnt[4],cnt[5]);
}
