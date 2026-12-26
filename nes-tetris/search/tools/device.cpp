// A device at the controller port that gives the next byte after every second latch, from random power-on states (dot, parity, flag, RAM), under both branch rules.
// Built on a copy of emulator/nes.hpp in which PS counts the latches (tools/device.sh).
// The device's list: the movie's bytes of those pictures in which the game latches. (Some pictures at the start have no latch; their bytes must be left out.)
// The reference is the movie itself, played one byte per picture without a device. Compared at equal numbers of latches: board, piece, lines, level, random number, in play.
// First the device is tried from the movie's own start; if that is not the movie at every picture, or not at the movie's level at the end, nothing else is done.
// usage: device ROM movie PICTURES RUNS SEED [RAM [SHIFT]]
// RAM: random (default), 00, FF, s4 / s8 / s128 (stripes of so many bytes 00 and FF), mostly (FF, one byte in ten random)
// SHIFT: the device is so many latches ahead (1: a latch counted twice, -1: one missed, 2 / -2: a whole picture)
#include "nes.hpp"
#include <vector>
#include <string>
static int SHIFT; static u32 rs; static u32 rnd(u32 m){ rs=rs*1664525u+1013904223u; return (u32)((u64)rs*m>>32); }
static std::vector<u8> in,dev; static std::vector<u32> h; static const u8 z[]={0x17,0x18,0x1A,0x60,0x61,0x62,0x64,0x70,0x71,0xBF,0xC0};
static u32 pos(const Nes&n){ u32 g=2166136261u; for(int j=0x400;j<0x4C8;j++) g=(g^n.ram[j])*16777619u; for(u8 a:z) g=(g^n.ram[a])*16777619u; return g; }
static void at(Nes&n,long p,int vbl){ n.power(0,0); n.cyc+=90000; n.mlast=NEVER-5; n.fs=3*n.cyc-p; static const long e[4]={240*341,241*341+1,261*341+1,261*341+339}; int k=0; while(k<4&&e[k]<=p) k++; if(k==4){ n.fs+=DOTS*LINES; k=0; } n.evk=k; n.vbl=vbl; n.boundary=0; n.set_ev(); }
struct Res{ long bad,first,pics; u64 viol; int lv,mode,state; };
static Res play(Nes&n,long N){ Res r={0,-1,0,0,0,0,0}; PS=0; long L=0; while(L<N&&r.pics<N+100){ n.boundary=0; while(!n.boundary){ long k=(PS+SHIFT)>>1; n.pad=k>=0?dev[k]:0; n.one(); n.skipidle(); } r.pics++; r.viol|=n.viol; if(PS/2==L) continue; L=PS/2; if(L<=N&&h[L]!=pos(n)){ if(r.first<0) r.first=L; r.bad++; if(r.bad>2000) break; } } r.lv=n.ram[0x64]; r.mode=n.ram[0xC0]; r.state=n.ram[0x68]; return r; }
int main(int c,char**v){ load_rom(v[1]); Nes::findwaits(); long N=atol(v[3]); int R=atoi(v[4]); rs=atoi(v[5])*7919+1; std::string K=c>6?v[6]:"random"; long M=N+3000; in.resize(M); FILE*f=fopen(v[2],"rb"); if((long)fread(in.data(),1,M,f)!=M) return 1; static Nes n;
  Nes::brq=1; Nes::parx=0; n.power(0,-1); PS=0; h.assign(1,0); int lv=0,mode=0; bool over=false; std::vector<long> gaps; for(long p=0;p<M;p++){ int q=PS; n.frame_run(in[p]); if(PS==q){ gaps.push_back(p); continue; } if(PS!=q+2){ puts("not two latches in one picture"); return 1; } dev.push_back(in[p]); h.push_back(pos(n)); if((long)dev.size()==N){ lv=n.ram[0x64]; mode=n.ram[0xC0]; } if((long)dev.size()<=N&&n.ram[0xC0]==4&&n.ram[0x68]==10) over=true; }
  if(getenv("OLD_DEVICE")){ puts("CONTROL: the list starts at picture 3 and keeps the bytes of later pictures without a latch"); dev.assign(in.begin()+3,in.end()); }
  printf("the movie, one byte per picture: pictures without a latch"); for(long g:gaps) printf(" %ld",g); printf("; after %ld latched pictures level %d, mode %d, game over seen: %s\n",N,lv,mode,over?"YES":"no");
  n.power(0,-1); SHIFT=0; Res r=play(n,N); printf("the device from the movie's own start: %ld pictures differ, level %d, mode %d\n",r.bad,r.lv,r.mode); if(r.bad||r.lv!=lv||r.mode!=mode||over){ puts("THE DEVICE DOES NOT PLAY THE MOVIE: stop"); return 1; }
  SHIFT=c>7?atoi(v[7]):0; int same=0,brief=0,lost=0; for(int i=0;i<R;i++){ Nes::brq=i&1; Nes::parx=rnd(2); long dot=rnd(DOTS*LINES); int vb=rnd(2); at(n,dot,vb); for(int j=0;j<2048;j++){ int s=K=="s4"?4:K=="s8"?8:K=="s128"?128:0; n.ram[j]=K=="00"?0:K=="FF"?255:s?(j/s&1?255:0):K=="mostly"?(rnd(10)?255:rnd(256)):rnd(256); }
    r=play(n,N); bool l=r.bad>2000; (r.bad==0?same:l?lost:brief)++; if(r.bad||r.lv!=lv) printf("rule %d dot %ld parity %d flag %d: %s, %ld pictures differ, first at latched picture %ld; then level %d mode %d\n",Nes::brq,dot,Nes::parx,vb,l?"LOST":"differs for a moment",r.bad,r.first,r.lv,r.mode); fflush(stdout); }
  printf("RAM %s, shift %d: %d starts: %d the movie's position at every picture, %d differ for a moment, %d lost\n",K.c_str(),SHIFT,R,same,brief,lost); }
