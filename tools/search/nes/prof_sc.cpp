// prof_sc ROM out frames : Super C, counts executed program offsets in random two-player play from the start code on
#include "nes.hpp"
#include "nesfast.hpp"
#include <vector>
using namespace std;
static u64 R=88172645463325252ull; static u32 rnd(){ R^=R<<13; R^=R>>7; R^=R<<17; return (u32)(R>>16); }
static u64 C[0x80000]; static u8 SL[0x80000]; static Nes a; static bool cnt=false;
static void fr(int p,int q){ a.pad=p; a.pad2=q; a.boundary=0; u64 lim=a.cyc+90000; while(!a.boundary&&a.cyc<lim&&!a.jam){ if(cnt&&a.pc>=0x8000){ u32 o=a.romoff(a.pc); C[o]++; SL[o]=a.pc>>13; } a.trip=0; a.one(); } }
int main(int c,char**v){ load_rom(v[1]); Nes::BUSY=0x1C; long F=atol(v[3]); a.power(0); auto go=[&](int x,int y,int k){ for(int i=0;i<k;i++) fr(x,y); }; go(0,0,30); go(0x10,0,2); go(0,0,60); { u8 Q[6]={1,2,4,8,0x80,0x40}; for(u8 k:Q){ go(k,0,2); go(0,0,2);} } go(0x20,0,2); go(0,0,4); go(0x10,0,2); go(0,0,10); int gd=0; while((a.ram[0x38]!=3||a.ram[0x18]!=4)&&gd++<3000) go(0,0,1); cnt=true;
 vector<Nes*> K; for(int i=0;i<4;i++){ K.push_back(new Nes); memcpy((void*)K.back(),(void*)&a,sizeof a); } long n=0; while(n<F){ memcpy((void*)&a,(void*)K[K.size()-1-rnd()%min<size_t>(K.size(),30)],sizeof a); u8 b1=1,b2=1; for(int i=0;i<300;i++){ if(rnd()%12==0) b1=(b1&0xC0)|(u8[]){1,1,9,8,0,2,5,1}[rnd()&7]; if(rnd()%12==0) b2=(b2&0xC0)|(u8[]){1,1,9,8,0,2,5,1}[rnd()&7]; b1^=0x40; b2^=0x40; if(rnd()%20==0) b1^=0x80; if(rnd()%20==0) b2^=0x80; fr(b1,b2); n++; } K.push_back(new Nes); memcpy((void*)K.back(),(void*)&a,sizeof a); if(K.size()>300){ delete K[0]; K.erase(K.begin()); } }
 int ml=0; for(auto*k:K) ml=max(ml,(int)k->ram[0x50]*256+k->ram[0x63]); fprintf(stderr,"furthest level %d screen %d\n",ml>>8,ml&255); nf::kB=Nes::BUSY; FILE*o=fopen(v[2],"w"); u64 h=1469598103934665603ull; for(u32 i=0;i<PRGN;i++) h=(h^PRG[i])*1099511628211ull; fprintf(o,"rom %016lx %u %d\n",h,PRGN,MAPPER);
 for(u32 i=0;i<PRGN;i++) if(C[i]){ int op=PRG[i],idle=0; if((op&0x1F)==0x10&&(i8)PRG[i+1]<0) idle=nf::idle_of(i,-(2+(i8)PRG[i+1]),op); if(op==0x4C){ int t=PRG[i+1]|PRG[i+2]<<8, pc=SL[i]<<13|(i&0x1FFF); if(t==pc) idle=1; else if(t<pc&&t>>13==pc>>13) idle=nf::idle_of(i,pc-t,op); } fprintf(o,"%u %d %lu %d %d %d %d\n",i,SL[i],C[i],op,PRG[i+1],PRG[i+2],idle!=0); } fclose(o); }
