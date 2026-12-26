// Do the key bytes alone decide the future? All fights, exact simulator with random buttons; before each picture the relaxed model gets ONLY the key bytes and the clock
// (everything else as at the bell), runs one picture with the real buttons and decisions, and its key must equal the real one. On a difference the missing byte is looked for.
// usage: keyall frames seed [lo hi]   env REAL=1: the published run instead of random play
#include "../src/simrec.hpp"
#include "../src/boot.hpp"
#include "../src/key.hpp"
#include <map>
#include <string>
#include <random>
int main(int c,char**v){ load_rom(ROMFILE); Sim::init(); Rx::init(); mkkey(); static bool isk[2048]; for(u16 k:KEY) isk[k]=true; int N=atoi(v[1]); int lo=c>3?atoi(v[3]):0,hi=c>4?atoi(v[4]):13; bool REAL=getenv("REAL"); static Nes n; static SimR s,s0; static Rx m;
  auto fix=[&](int j){ return (j>=0x302&&j<0x312)||(j>=0x1C0&&j<0x200); };
  for(int k=lo;k<=hi;k++){ std::mt19937 r(atoi(v[2])+k); std::vector<u8> in; bootfight(n,k); s.from(n); s0=s; m.from(n); static u8 T[2048],ps[2048],key[2048],q[2048]; memcpy(T,m.ram,2048); if(REAL){ char f[99]; sprintf(f,"local/tas/fights/%02d_%s",k,OPN[k]); in=readf((std::string(f)+".in").c_str()); auto b=readf((std::string(f)+".bell").c_str()); memcpy(s.ram,b.data(),2048); N=in.size()-1; }
    std::map<int,long> miss,D; long cmp=0,df=0,none=0; u8 b=0; int hold=0; long life=0; int bs=0;
    for(int i=0;i<N;i++){ if(REAL) b=in[i]; else { if(hold--<=0){ hold=r()%10; static const u8 B[]={0,0x80,0x40,0x88,0x48,1,2,4,8,0x10,0x90,0x18,0,0,0x40,0x80}; b= r()%10? B[r()%16] : r()&255; if(r()%2==0) hold=0; }
        if(s.ram[0]!=1||++life>9000){ s=s0; s.ram[0x18]=r(); s.ram[0x19]=r(); s.ram[0x1E]=r(); life=0; } if(r()%300==0&&!s.ram[0x301]&&s.ram[0x391]&&s.ram[0x398]){ s.ram[0x391]=0x60; int w=r()%4; if(w==0) s.ram[0x342]=r()%4; if(w==1) s.ram[0x398]=1+r()%0x60; if(w==2) s.ram[0x324]=9; } }
      memcpy(ps,s.ram,2048); if(!s.frame(b)){ if(REAL) break; s=s0; continue; } if(s.ram[0]!=1) { if(REAL) break; continue; } cmp++;
      memcpy(key,T,2048); for(int j=0;j<2048;j++) if(isk[j]||fix(j)) key[j]=ps[j];
      auto run=[&](const u8*from)->int{ m.load(from); m.s=s.s; m.OV=s.ov; bool ok=m.frame(INT[0],s.lk,s.nl); int d=ok?0:99; if(m.usedluck!=s.nl) d++; for(int j=0;j<2048;j++) if(isk[j]&&s.ram[j]!=m.ram[j]&&j!=0x52&&j!=0x53){ d++; } return d; };
      int d=run(key); if(!d) continue; for(int j=0;j<2048;j++) if(isk[j]&&s.ram[j]!=m.ram[j]&&j!=0x52&&j!=0x53) D[j]++; df++; if(df>4000){ continue; }
      // smallest set of further bytes: take all real bytes, put the ones back that are not needed
      memcpy(q,ps,2048); int full=run(q); if(full){ none++; continue; } std::vector<int> cand; for(int j=0;j<2048;j++) if(!isk[j]&&!fix(j)&&ps[j]!=T[j]) cand.push_back(j); for(size_t w=cand.size();w>=1;w/=2) for(size_t a=0;a<cand.size();a+=w){ static u8 z[2048]; memcpy(z,q,2048); for(size_t e=a;e<a+w&&e<cand.size();e++) z[cand[e]]=T[cand[e]]; if(!run(z)) memcpy(q,z,2048); }
      for(int j:cand) if(q[j]!=T[j]) miss[j]++; }
    printf("%2d %-7s pictures %ld, key not enough in %ld (not explained %ld) | missing bytes:",k,OPN[k],cmp,df,none); for(auto&x:miss) printf(" %03X:%ld",x.first,x.second); printf(" | wrong after it:"); int z=0; for(auto&x:D) if(z++<12) printf(" %03X:%ld",x.first,x.second); puts(""); fflush(stdout); } }
