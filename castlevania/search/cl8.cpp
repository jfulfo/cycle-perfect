// cl8 ROM dir seconds seed outprefix weapon(hex or -) states...
// Climb on the TRUE frame length (the frame is run again with the interrupt held back until the main program is idle),
// bonus when the points tile C7 is on screen. If a weapon is given, $015B is set BY HAND at the start.
#include "state.hpp"
#include "nesfast.hpp"
#include <vector>
#include <map>
#include <unordered_set>
#include <string>
#include <chrono>
#include <cmath>
#include <algorithm>
using namespace std;
static u64 R=88172645463325252ull;
static u32 rnd(){ R^=R<<13; R^=R>>7; R^=R<<17; return (u32)(R>>16); }
struct H{ static constexpr bool IGN=true,BND=true,PRE=true; bool hit=false; int b6=0; u64 end5=0;
  bool before(Nes&n){ int b=(n.pm[0]>>14)&7; if(n.pc==0x838A){ if(b==5){ hit=true; return true; } if(b) b6++; return false; }
    if(n.pc==0xC199&&b==5&&n.y!=5) end5=n.cyc; return false; }
  bool after(Nes&){ return false; } };
struct Ind{ int st; vector<u8> in; double b; int uses; };
static Nes w,pv,q;
static vector<u8>*PI=0; static void save(const char*fn,int f0,const vector<u8>&in,size_t n){ FILE*o=fopen(fn,"wb"); fwrite(&f0,4,1,o); if(PI) fwrite(PI->data(),1,PI->size(),o); fwrite(in.data(),1,n,o); fclose(o); }
int main(int c,char**v){
  load_rom(v[1]); Nes::BUSY=0x1B; double T=atof(v[3]); R^=(u64)atoll(v[4])*0x9E3779B97F4A7C15ull;
  int wp=v[6][0]=='-'?-1:strtol(v[6],0,16);
  auto t0=chrono::steady_clock::now(); auto el=[&]{ return chrono::duration<double>(chrono::steady_clock::now()-t0).count(); };
  nf::watch_pc(0,0x838A); nf::watch_pc(1,0xC199);
  vector<Nes*> S; vector<int> F;
  for(int i=7;i<c;i++){ Nes*n=new Nes; int f=atoi(v[i]);
    if(load_state(*n,v[2],f)&&n->ram[0x18]==5&&!n->ram[0x22]){ if(wp>=0) n->ram[0x15B]=wp; S.push_back(n); F.push_back(f); } }
  if(S.empty()){ puts("no usable state"); return 1; }
  vector<u8> preIn; if(getenv("PRE")){ string l=getenv("PRE"); size_t k=l.find(':'); int up=atoi(l.c_str()+k+1); FILE*u=fopen(l.substr(0,k).c_str(),"rb"); int b0; if(!u||fread(&b0,4,1,u)!=1||b0!=F[0]){ puts("prefix does not fit"); return 1; } preIn.resize(4000); preIn.resize(fread(preIn.data(),1,4000,u)); fclose(u); preIn.resize(up-b0); for(u8 x:preIn){ S[0]->pad=x; S[0]->boundary=0; nf::run(*S[0],S[0]->cyc+90000); } printf("after the movie inputs to %d: weapon %X cam %02X%02X stage %02X mode %02X life %02X paused %d busy %d\n",up,S[0]->ram[0x15B],S[0]->ram[0x41],S[0]->ram[0x40],S[0]->ram[0x28],S[0]->ram[0x18],S[0]->ram[0x45],S[0]->ram[0x22],S[0]->ram[0x1B]); }
  PI=&preIn; int goal=getenv("GOAL")?atoi(getenv("GOAL")):0; long pairs=0; int nearest=999; map<string,int> Pk; double pL=0; int bestgap=9999; map<int,int> gaps;
  vector<Ind> pop; map<string,int> C; unordered_set<u64> tabs,tabsp; long ev=0,ends=0,lateF=0,latep=0,nb6=0,pre4c=0,gd=0; double gE=0; int gV=0; double best=0; int lmax=0,sv=0; int stage=S[0]->ram[0x28];
  if(getenv("POP")){ string l=getenv("POP"); size_t a0=0; while(a0<l.size()){ size_t b0=l.find(',',a0); if(b0==string::npos) b0=l.size(); FILE*u=fopen(l.substr(a0,b0-a0).c_str(),"rb"); a0=b0+1; if(!u) continue; int h[2]; double b; while(fread(h,4,2,u)==2&&fread(&b,8,1,u)==1){ Ind N; N.uses=0; if(getenv("REEVAL")) b=1; N.b=b; N.in.resize(h[1]); if(fread(N.in.data(),1,h[1],u)!=(size_t)h[1]) break; N.st=-1; for(size_t i=0;i<F.size();i++) if(F[i]==h[0]) N.st=i; if(N.st>=0&&pop.size()<300){ pop.push_back(N); if(b>best) best=b; } } fclose(u); } printf("loaded %zu, best %.0f\n",pop.size(),best); }
  while(el()<T){
    Ind N;
    if(pop.size()<60||rnd()%10==0){
      N.st=rnd()%S.size(); int L=60+rnd()%500; u8 p=0;
      for(int i=0;i<L;i++){ if(rnd()%20==0){ static const u8 D[12]={1,1,1,2,1,8,4,0,5,9,9,10}; p=(p&0xC0)|D[rnd()%12]; } if(rnd()%8==0) p^=0x40; if(rnd()%12==0) p^=0x80; N.in.push_back(p); }
    } else {
      int k=0; double bs=-1;
      for(int i=0;i<5;i++){ int j=rnd()%pop.size(); double s=pow(1.6,(pop[j].b-best)/400.0)/sqrt(pop[j].uses+2.0)*(0.3+(rnd()%1000)/1000.0); if(s>bs){ bs=s; k=j; } }
      pop[k].uses++; N=pop[k]; int m=N.in.size(),nm=1+rnd()%3;
      for(int z=0;z<nm;z++){
        int p=max(0,m-1-(int)(rnd()%(rnd()&1?60:240)));
        switch(rnd()%6){
          case 0: for(int i=p;i<min(m,p+1+(int)(rnd()%8));i++) N.in[i]^=(rnd()&1)?0x80:0x40; break;
          case 1: { static const u8 D[9]={0,1,2,4,8,9,10,5,6}; u8 d=D[rnd()%9]; int e=min(m,p+1+(int)(rnd()%30)); for(int i=p;i<e;i++) N.in[i]=(N.in[i]&0xF0)|d; break; }
          case 2: { int L=1+rnd()%12; N.in.insert(N.in.begin()+p,L,N.in[p]); break; }
          case 3: { int L=1+rnd()%12; if(m>p+L+5){ vector<u8> t(N.in.begin(),N.in.begin()+p); t.insert(t.end(),N.in.begin()+p+L,N.in.end()); N.in=t; } break; }
          default: N.in[p]|=0x40; if(rnd()&1) N.in[p]|=8;
        }
        m=N.in.size();
      }
      for(int i=0;i<16;i++) N.in.push_back(N.in.back());
      if(N.in.size()>900) N.in.resize(900);
    }
    N.uses=0; ev++; memcpy((void*)&w,(void*)S[N.st],sizeof(Nes)); double bb=0; size_t bm=0; u64 fst=w.cyc; int lastpt=-9,lastgood=-1;
    for(size_t i=0;i<N.in.size();i++){
      H h; w.pad=N.in[i]; w.boundary=0; if(!w.ram[0x1B]) fst=w.cyc; nf::run_hook(w,w.cyc+90000,h);
      if(w.jam||w.ram[0x18]!=5||w.ram[0x28]!=stage) break;
      nb6+=h.b6; double L=h.hit?30500:h.end5>fst?(double)(h.end5-fst):0; if(L>30500) L=30500; if(w.ram[0x1B]) lateF++; bool pt=false,good=false,pair=false;
      for(int k=0x44;k<0x100;k+=4) if(w.ram[0x201+k]==0xC7&&w.ram[0x202+k]==2&&w.ram[0x200+k]<0xF0){ pt=true; u8 y=w.ram[0x200+k]; bool hy=y==0x81||y==0x82||y==0x85||y==0x87||y==0x89||y==0x8B||(y>=0x8D&&y<=0x94)||y==0xC8||y==0xCB||y==0xCD||y==0xD1||y==0xD3; if(hy) good=true; if(hy&&w.ram[0x1FF+k]==0x4C){ pre4c++; pair=true; } }
      if(good){ int vis=0,kk=0; for(int k=17;k<64;k++){ vis+=w.ram[0x200+k*4]<0xF0; if(w.ram[0x201+k*4]==0xC7&&w.ram[0x202+k*4]==2&&w.ram[0x200+k*4]<0xF0) kk=k; } if(L>gE){ gE=L; gV=vis; } int j=kk==17?16:kk-1; if(w.ram[0x200+j*4]<0xF0) gd++; } latep+=good; if(L>lmax) lmax=L; double sc=L+(pair?4500:good?3000:pt?800:0);
      if(goal){ sc=0; int bd=999; for(int k=17;k<64;k++) if(w.ram[0x201+k*4]==0xC7&&w.ram[0x202+k*4]==2&&w.ram[0x200+k*4]<0xF0){ int j=k==17?16:k-1; bd=min(bd,abs((int)w.ram[0x203+j*4]-0x4C)); if(lastpt!=(int)i-1){ char t[60]; sprintf(t,"%03X@%02X",((w.ram[0x41]<<8|w.ram[0x40])+w.ram[0x203+k*4])&0xFFF,w.ram[0x200+k*4]); Pk[t]++; } lastpt=i; }
        if(goal==1){ if(pt) sc=(good?20000:15000)+L/20-20*bd; else sc=L/20; if(good&&bd<nearest) nearest=bd; if(good&&bd==0){ sc=26000+L; pairs++; if(pairs<=60||L>pL){ char fn[300]; sprintf(fn,"%s_pair_%ld_L%.0f.inp",v[5],pairs,L); if(pairs<=60||L>pL+300) save(fn,F[N.st],N.in,i+1); } if(L>pL) pL=L; } }
        if(good) lastgood=i; if(goal==3){ int gap=lastgood<0?400:min(400,(int)i-lastgood); if(h.hit){ sc=40000-50*gap; gaps[min(gap,399)]++; if(gap<bestgap){ bestgap=gap; char fn[300]; sprintf(fn,"%s_gap_%d.inp",v[5],gap); save(fn,F[N.st],N.in,i+1); } } else sc=L/4+(gap<150?4000-20*gap:0); }
        if(goal==2) sc=good?10000+L:pt?5000+L/2:L/4; }
      if(sc>bb){ bb=sc; bm=i; }
      if(h.hit){
        char t[60]; sprintf(t,"bank 5%s cam %02X0",good?" with points at a good height":pt?" with points":"",(w.ram[0x41]<<4|w.ram[0x40]>>4)); C[t]++;
        {
          u64 hs=1469598103934665603ull; for(int k=0x44;k<0x100;k++){ hs^=w.ram[0x200+k]; hs*=1099511628211ull; }
          if(tabs.insert(hs).second){
            if(pt) tabsp.insert(hs);
            memcpy((void*)&q,(void*)&w,sizeof(Nes)); int m=0,bz=0;
            for(int z=0;z<700&&bz<100;z++){ q.pad=0; q.boundary=0; nf::run(q,q.cyc+90000); if(q.jam||(z==6&&q.ram[0x18]<0xA)) break; bz=q.ram[0x1B]?bz+1:0; if(q.ram[0x18]==0xF&&q.ram[0x19]<16&&q.ram[0x19]>=5) m++; }
            bool e=m>100; ends+=e;
            if(e||sv++<120||pt){ char fn[300]; sprintf(fn,"%s_%s_%zu.inp",v[5],e?"ENDING":pair?"pair":good?"good":pt?"points":"b5",tabs.size()); save(fn,F[N.st],N.in,i+1); if(e) printf("ENDING %s\n",fn); }
          }
        }
        break;
      }
    }
    if(bb>best) best=bb;
    if(!bm) continue;
    N.in.resize(bm+1); N.b=bb;
    if(pop.size()<300) pop.push_back(N);
    else { int j=rnd()%pop.size(); for(int i=0;i<4;i++){ int k=rnd()%pop.size(); if(pop[k].b<pop[j].b) j=k; } if(pop[j].b<=N.b+100) pop[j]=N; }
  }
  { string fn=string(v[5])+".pop"; FILE*o=fopen(fn.c_str(),"wb"); for(auto&N:pop){ int h[2]={F[N.st],(int)N.in.size()}; fwrite(h,4,2,o); fwrite(&N.b,8,1,o); fwrite(N.in.data(),1,N.in.size(),o); } fclose(o); }
  if(goal){ printf("goal %d: nearest X distance %d, pairs %ld, longest bank 5 with a pair %.0f; pickups:",goal,nearest,pairs,pL); vector<pair<int,string>> o; for(auto&z:Pk) o.push_back({-z.second,z.first}); sort(o.begin(),o.end()); for(int i=0;i<14&&i<(int)o.size();i++) printf(" %s:%d",o[i].second.c_str(),-o[i].first); puts(""); }
  if(goal==3){ printf("goal 3: crashes by frames since the last fitting points (0 = together): best %d |",bestgap); int k=0; for(auto&z:gaps) if(k++<14) printf(" %d:%d",z.first,z.second); puts(""); }
  printf("best with good points: bank 5 until %.0f, sprites drawn then %d, slot before drawn (not left over) %ld\n",gE,gV,gd);
  printf("SUM weapon %s states %zu tries %ld bank 5 mapped until at most %d, best score %.0f, lag frames %ld, frames with points at a good height %ld (after X=4C: %ld), harmless bank6 %ld | bank5 tables %zu, with points %zu, endings %ld |",v[6],S.size(),ev,lmax,best,lateF,latep,pre4c,nb6,tabs.size(),tabsp.size(),ends);
  for(auto&z:C) printf(" %s: %d;",z.first.c_str(),z.second);
  puts("");
}
