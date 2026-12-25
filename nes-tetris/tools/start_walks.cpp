// Can every power-on position be brought into the SAME complete state as the movie, by buttons in the menus?
// While the level menu is open, each picture takes 3 or more random numbers but adds 1 to the frame counter; each visit has a picture without interrupt and
// some without drawing. So visits of chosen length shift random number, frame counter, odd/even picture, parity and picture position against each other.
// The walk ends by entering the title screen in step with the movie; from there the movie's own buttons are played.
// usage: join ROM in.bin RULE ALIGN PARITY CHECK CLASSES MAXWALKS SEED OUTDIR   (movie: its rule, position and parity; CLASSES: lines "count dot parity flag kind",
// kind 0..4 = place of the first byte that differs from the warm-start mark; walks that exist already in OUTDIR are skipped)     CHECK: picture of the movie at which the complete states are compared once more
#include "nes.hpp"
#include "flat.hpp"
#include <map>
#include <algorithm>
static std::vector<u8> in; static std::vector<int> IX(65536,-1);
static void tab(){ u8 a=0x89,b=0x88; for(int i=0;i<32767;i++){ if(IX[a<<8|b]>=0) break; IX[a<<8|b]=i; u8 x=((a^b)>>1)&1; u8 na=(a>>1)|(x<<7); u8 nb=(b>>1)|((a&1)<<7); a=na; b=nb; } }
static void at(Nes&n,long p,int vbl){ n.power(0,0); n.cyc+=90000; n.mlast=NEVER-5; n.fs=3*n.cyc-p; static const long e[4]={240*341,241*341+1,261*341+1,261*341+339}; int k=0; while(k<4&&e[k]<=p) k++; if(k==4){ n.fs+=DOTS*LINES; k=0; } n.evk=k; n.vbl=vbl; n.boundary=0; n.set_ev(); }
static std::string key(const Nes&n){ FS a; flat(n,a); std::string s((const char*)a.b.data(),a.b.size()); size_t i=0; for(;i<a.nm.size();i++) if(a.nm[i]=="parity+000") break; s[i]=(char)((n.cyc^Nes::parx)&1); return s; }
static u32 rs=1; static u32 rnd(u32 m){ rs=rs*1664525u+1013904223u; return (u32)((u64)rs*m>>32); }
static int ix(const Nes&n){ return IX[n.ram[0x17]<<8|n.ram[0x18]]; }
static std::string clocks(const Nes&n){ char t[80]; sprintf(t,"odd %d parity %d pc %04X dot %lld",n.odd,(int)((n.cyc^Nes::parx)&1),n.pc,(long long)(3*n.cyc-n.fs)-240*341); return t; }
static void mem(Nes&n,int kind){ static const u8 W[5]={0x12,0x34,0x56,0x78,0x9A}; memset(n.ram,0,2048); for(int i=0;i<kind;i++) n.ram[0x750+i]=W[i]; n.ram[0x750+kind]=W[kind]+1; }
int main(int c,char**v){ if(c<11) return 1; load_rom(v[1]); Nes::brq=atoi(v[3]); int mal=atoi(v[4]),mpar=atoi(v[5]); tab(); long E=atol(v[6]); struct St{ long p; int par,vb,kind; }; std::vector<St> L; { long cnt,p,a,b,k; FILE*q=fopen(v[7],"r"); if(!q) return 1; while(fscanf(q,"%ld %ld %ld %ld %ld",&cnt,&p,&a,&b,&k)==5) L.push_back({p,(int)a,(int)b,(int)k}); fclose(q); }
  int T=atoi(v[8]); rs=atoi(v[9])*7919+1; std::string OD=v[10]; in.resize(E); FILE*f=fopen(v[2],"rb"); if(fread(in.data(),1,E,f)!=(size_t)E) return 1; const long M=285,K=400,B=260; // M: the movie waits in the title screen; K: first comparison; B: the last pictures before M are used for short trips
  static Nes R,RK,RE,n,q,l,z; Nes::parx=mpar; R.power(0,mal); for(long i=0;i<M;i++) R.frame_run(in[i]); RK=R; for(long i=M;i<K;i++) RK.frame_run(in[i]); RE=RK; for(long i=K;i<E;i++) RE.frame_run(in[i]); std::string rk=key(RK),re=key(RE); int ri=ix(R),rb=R.ram[0xB1]; if(R.ram[0xC0]!=1) return 2;
  long tot=0,ok=0,longest=0,vars=0; std::map<std::string,long> seen; std::vector<u8> mv,mb; for(auto&st:L){ long p=st.p; int par=st.par,vb=st.vb,kind=st.kind; tot++; char fn[400]; sprintf(fn,"%s/p%ld_%d_%d_%d.bin",OD.c_str(),p,par,vb,kind); if(FILE*o=fopen(fn,"rb")){ fclose(o); ok++; continue; } Nes::parx=par; bool got=false; int t=0; long mine=0,best=0; int ramdiff=0;
      for(;t<T&&!got;t++){ mv.clear(); at(n,p,vb); mem(n,kind); auto go=[&](Nes&a,int b){ a.frame_run(b); mv.push_back(b); }; auto upto=[&](Nes&a,int md,int b){ int g=0; while(a.ram[0xC0]!=md&&g<700){ go(a,g%4==3?b:0); g++; } for(int i=0;i<6;i++) go(a,0); return a.ram[0xC0]==md; };
        for(int i=0;i<10;i++) go(n,0); if(!upto(n,1,0x10)||!upto(n,2,0x10)) continue; for(int i=0;i<12;i++) go(n,i%4==0?0x04:0); // music off at once: otherwise a long wait leaves traces in the music player's memory
        int tr=1+rnd(4); bool bad=false; for(int i=0;i<tr&&!bad;i++){ bad=!upto(n,3,0x10); int w=4+rnd(30); if(i<tr-1){ for(int j=0;j<w;j++) go(n,0); bad=bad||!upto(n,2,0x40); } } if(bad) continue;
        for(int j=0;j<300&&!got;j++){ go(n,0); l=n; std::vector<u8> keep=mv; bool b2=upto(n,2,0x40); long x=((ri-ix(n))%32767+32767)%32767; if(b2&&x>B+20&&((x-(u8)(rb-n.ram[0xB1]))&255)==0){ q=n; for(long i=0;i<x-B;i++) go(q,0); mb=mv;
              for(int u=0;u<60&&!got;u++){ z=q; mv=mb; vars++; mine++; size_t end=mb.size()+B; int k2=rnd(8); for(int i=0;i<k2;i++){ if(mv.size()+60>end) break; upto(z,1,0x40); int w=rnd(10); for(int a=0;a<w;a++) go(z,0); upto(z,2,0x10); w=rnd(10); for(int a=0;a<w;a++) go(z,0); } int dl=17+rnd(8); if(mv.size()+dl>end) continue; while(mv.size()+dl<end) go(z,0); while(mv.size()<end) go(z,mv.size()+dl==end?0x40:0);
                if(z.ram[0xC0]!=1||ix(z)!=ri||z.ram[0xB1]!=rb||z.ram[0xB2]!=R.ram[0xB2]) continue; for(long i=M;i<K;i++) z.frame_run(in[i]); seen[clocks(z)]++; std::string k=key(z); if(k!=rk){ ramdiff+=memcmp(k.data(),rk.data(),2048)!=0; continue; }
                for(long i=K;i<E;i++) z.frame_run(in[i]); if(key(z)!=re){ puts("EQUAL AT FIRST, NOT LATER"); return 3; } got=true; best=mv.size(); longest=std::max(longest,best); { std::string tm=std::string(fn)+".tmp"; FILE*o=fopen(tm.c_str(),"wb"); fwrite(mv.data(),1,mv.size(),o); fclose(o); rename(tm.c_str(),fn); } } }
          n=l; mv=keep; } }
      ok+=got; printf("position %ld parity %d flag %d kind %d: %s, %ld pictures of menus (%d walks, %ld endings tried, %d of them with other RAM)\n",p,par,vb,kind,got?"SAME COMPLETE STATE":"NOT REACHED",best,t,mine,ramdiff); fflush(stdout); }
  printf("%ld starts, %ld in the movie's own complete state at its pictures %ld and %ld; longest menu walk %ld pictures; %ld endings\nclocks seen at picture %ld (the movie: %s):\n",tot,ok,K,E,longest,vars,K,(Nes::parx=mpar,clocks(RK)).c_str()); for(auto&s:seen) printf("  %s: %ld\n",s.first.c_str(),s.second); }
