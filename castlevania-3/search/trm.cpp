// BUTTONS ONLY. FOLLOWER for several machines at once: the same buttons must keep every machine (B = BizHawk, 6 = Mesen 26/7, 4 = Mesen 24/7) frame by frame on the reference
// (the finished file in the BizHawk machine), $1F and other bytes that do not touch play left out; harmless button noise moves $1F.
// usage: trm rom reference.inp MACHINES secs procs out.inp      env W0 = first frame with noise (340), LEN = follow only to this frame
#include "nes.hpp"
#include "nesfast.hpp"
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include <atomic>
#include <vector>
#include <string>
#include <chrono>
#include <algorithm>
using namespace std; static u64 R; static u32 rnd(){ R^=R<<13; R^=R>>7; R^=R<<17; return (u32)(R>>16); }
static vector<u8> rd_(const char*fn){ vector<u8> v; FILE*f=fopen(fn,"rb"); if(!f){ puts(fn); exit(1);} int c; while((c=fgetc(f))!=EOF) v.push_back(c); fclose(f); return v; }
const int MX=3; static int NM; static char MT[MX+1]; static void setm(char m){ if(m=='B'){ Nes::MES=0; Nes::IR5=1; Nes::IL5=1; EXPB=true; } else { Nes::MES=1; Nes::IR5=0; Nes::IL5=2; EXPB=false; } }
static void pw(Nes&n,char m){ setm(m); n.power(0); if(m=='4'){ n.fs+=2; n.ev=n.fs/3; } }
static void go1(Nes&n,char m,u8 a,u8 b){ setm(m); nf::frame_run(n,a,b); }
static bool slow(Nes&n,char m,u8 a,u8 b){ setm(m); n.pad=a; n.pad2=b; n.boundary=0; u64 lim=n.cyc+90000; while(!n.boundary&&!n.jam&&n.cyc<lim){ n.one(); n.trip=0; } return n.boundary&&!n.jam; }
struct St{ Nes n[MX]; int nd,f; }; struct Nd{ int par,off,len; }; const int BK=16,KP=8,NN=3000000; const long NB=900000000;
struct Sh{ atomic_flag lk; atomic<int> nn,stop,top,done; atomic<long> nb,ep,fr; atomic<int> cnt[4000]; atomic<int> why[MX][2048]; Nd nd[NN]; };
static Sh*S; static St*P; static u8*B; static u8 (*rf_)[2048]; static vector<u8> t; static int NT,FE;
struct Lk{ Lk(){ while(S->lk.test_and_set(memory_order_acquire)) usleep(5); } ~Lk(){ S->lk.clear(memory_order_release); } };
static bool plr(const u8*a,const u8*b){ static const int K[]={0x18,0x19,0x1A,0x2A,0x32,0x33,0x34,0x35,0x3A,0x3B,0x3C,0x56,0x57,0x84,0x86,0x438,0x41C,0x565,0x7E,0x7F}; for(int k:K) if(a[k]!=b[k]) return false; return true; }
static bool all(const u8*a,const u8*b,u8*dk=0){ static bool ig[2048],in=false; if(!in){ in=true; for(int k:{0x10,0x1D,0x1F,0x20,0x61,0xA8,0x26,0x27,0x28,0x29,0x7F5,0x7F8,0x7F9,0x7FA,0x7FB,0x7FC,0x7FD,0x7FE,0x7FF}) ig[k]=true; for(int k=0;k<16;k++) ig[k]=true; for(int k=0x100;k<0x400;k++) ig[k]=true; for(int k=0xE0;k<0x100;k++) ig[k]=true; for(int k=0x6A0;k<0x6B0;k++) ig[k]=true; } bool ok=true; for(int k=0;k<2048;k++) if(a[k]!=b[k]&&!ig[k]){ ok=false; if(dk) dk[k]=1; else break; } return ok; }
static int addnode(int par,const vector<u8>&in,int len){ if(S->nn>=NN-1||S->nb+len>=NB){ S->stop=1; return -1; } int k=S->nn++; long o=S->nb.fetch_add(len); memcpy(B+o,in.data(),len); S->nd[k]={par,(int)o,len}; return k; }
static vector<u8> chain(int k){ vector<int> ch; for(;k>=0;k=S->nd[k].par) ch.push_back(k); vector<u8> r; for(int i=ch.size()-1;i>=0;i--) r.insert(r.end(),B+S->nd[ch[i]].off,B+S->nd[ch[i]].off+S->nd[ch[i]].len); return r; }
static bool ending(const St&w,int BB){ static Nes z; for(int m=0;m<NM;m++){ z=w.n[m]; z.trip=0; bool k=slow(z,MT[m],BB>>8,BB&255); for(int g=0;g<4&&k;g++) k=slow(z,MT[m],0,0); if(!k||z.ram[0x18]!=0x0C) return false; for(int g=0;g<1500&&k;g++) k=slow(z,MT[m],0,0); if(!k||z.ram[0x18]!=0x0C||z.ram[0x19]<0x0B) return false; } return true; }
int main(int c,char**v){ load_rom(v[1]); setvbuf(stdout,0,_IOLBF,0); t=rd_(v[2]); strncpy(MT,v[3],MX); NM=strlen(MT); double T=atof(v[4]); int np=atoi(v[5]); NT=t.size()/2; FE=getenv("LEN")?atoi(getenv("LEN")):NT-1; bool fin=FE==NT-1; int SF=getenv("SF")?atoi(getenv("SF")):24300; int W0=getenv("W0")?atoi(getenv("W0")):340;
 rf_=(u8(*)[2048])malloc((size_t)(NT+2)*2048); { static Nes n; pw(n,'B'); for(int i=0;i<NT;i++){ go1(n,'B',t[2*i],t[2*i+1]); memcpy(rf_[i+1],n.ram,2048); if(n.trip&~T_MISALIGN&&i<NT-1){ printf("reference trips at %d\n",i+1); return 1; } } }
 int dr=0; for(int i=W0;i<NT-10;i++){ u8 a=rf_[i+1][0xFA],b=rf_[i+1][0xFB]; if(a!=t[2*i]||b!=t[2*i+1]) dr++; t[2*i]=a; t[2*i+1]=b; } printf("reference %d frames, buttons not taken by the game in %d frames; machines %s\n",NT,dr,MT);
 auto mm=[](size_t z){ void*q=mmap(0,z,PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANONYMOUS|MAP_NORESERVE,-1,0); if(q==MAP_FAILED){ puts("mmap"); exit(1); } return q; }; int NBK=FE/BK+2; S=(Sh*)mm(sizeof(Sh)); P=(St*)mm(sizeof(St)*(size_t)NBK*KP); B=(u8*)mm(NB); auto t0=chrono::steady_clock::now(); auto el=[&](){ return chrono::duration<double>(chrono::steady_clock::now()-t0).count(); };
 vector<u8> pre=t; if(getenv("PRE")) pre=rd_(getenv("PRE")); static St s0; for(int m=0;m<NM;m++){ pw(s0.n[m],MT[m]); for(int f=0;f<W0;f++){ go1(s0.n[m],MT[m],pre[2*f],pre[2*f+1]); s0.n[m].trip=0; } u8 dk[2048]={0}; if(!all(s0.n[m].ram,rf_[W0],dk)){ printf("machine %c differs at frame %d:",MT[m],W0); int z=0; for(int k=0;k<2048;k++) if(dk[k]&&z++<20) printf(" %03X:%02X/%02X",k,rf_[W0][k],s0.n[m].ram[k]); puts(""); } s0.n[m].trip=0; }
 for(int id=0;id<np;id++) if(fork()==0){ R=88172645463325252ull^((u64)(id+1)*0x9E3779B97F4A7C15ull); for(int i=0;i<9;i++) rnd(); static St w; vector<u8> in; int fc=0; while(el()<T&&!S->stop&&!S->done){ S->ep++; in.clear(); int top=S->top; bool fresh=top==0||rnd()%2000==0; int f;
   if(fresh){ memcpy((void*)&w,(void*)&s0,sizeof w); w.nd=-1; f=W0; for(int i=0;i<2*W0;i++) in.push_back(pre[i]); }
   else { int b=top; while(b>0&&rnd()%100<60) b--; if(rnd()%2) b=max(1,top-(int)(rnd()%(rnd()%2?20:90))); while(b>0&&S->cnt[b]==0) b--; if(S->cnt[b]==0) continue; Lk l; int k=rnd()%min<int>(KP,S->cnt[b]); memcpy((void*)&w,(void*)&P[b*KP+k],sizeof(St)); f=w.f; }
   int nl=rnd()%5?10+rnd()%200:0; int np_=(int[]){2,5,12,30,80}[rnd()%5]; int kind=rnd()%3; int LM=rnd()%5?24:300; bool sel=f<SF&&rnd()%8; int lastgood=f,nz=nl; int bad[MX]={0}; bool brk=false; int bm=0;
   for(;f<FE&&f-lastgood<LM&&!brk;){ u8 a=t[2*f],b=t[2*f+1]; if(nz>0&&f<NT-8){ nz--; if(rnd()%np_==0){ u8 z=sel?0x20:kind==0?0x40:kind==1?(1<<(rnd()%8)):(u8[]){0x40,8,4,0x80}[rnd()%4]; if(z!=0x10&&(sel||z!=0x20)){ u8 a2=a^z; if((a2&3)!=3&&(a2&12)!=12) a=a2; } } } in.push_back(a); in.push_back(b); f++; bool ok=true;
     for(int m=0;m<NM;m++){ go1(w.n[m],MT[m],a,b); S->fr++; if(w.n[m].trip&~T_MISALIGN){ brk=true; bm=m; break; } w.n[m].trip=0; if(!plr(w.n[m].ram,rf_[f])){ ok=false; if(++bad[m]>2){ brk=true; bm=m; break; } } else { bad[m]=0; if(ok&&!all(w.n[m].ram,rf_[f])) { ok=false; bm=m; } } }
     if(brk) break; if(ok){ lastgood=f; if(f%BK==0){ int q=f/BK; if(S->cnt[q]<KP||rnd()%10==0){ Lk l; int nd=addnode(w.nd,in,in.size()); if(nd<0) break; int c0=S->cnt[q]; int at=c0<KP?c0:rnd()%KP; w.nd=nd; w.f=f; memcpy((void*)&P[q*KP+at],(void*)&w,sizeof(St)); if(c0<KP) S->cnt[q]=c0+1; in.clear(); if(q>S->top){ S->top=q; if(q%125==0) printf("[%4.0fs] follows to frame %d\n",el(),f); } } } } }
   if(f>=FE&&!brk&&lastgood>=FE-2){ int gv=-1; if(!fin) gv=0; else if(fc++<4000){ for(int BB:{(int)(t[2*NT-2]<<8|t[2*NT-1])}) if(ending(w,BB)){ gv=BB; break; } printf("arrival at the last frame, 1F %02X -> %s\n",w.n[0].ram[0x1F],gv>0?"ENDING on every machine":"no"); if(gv>0){ in.push_back(gv>>8); in.push_back(gv&255); } }
     if(gv>=0){ Lk l; if(!S->done){ S->done=1; int nd=addnode(w.nd,in,in.size()); vector<u8> r=chain(nd); FILE*g=fopen(v[6],"wb"); fwrite(r.data(),1,r.size(),g); fclose(g); printf("DONE at %.0f s: %s frames %zu last pad 2 %02X\n",el(),v[6],r.size()/2,gv); } } }
   else if(f/BK>=S->top-1&&S->ep%9973==0){ u8 dk[2048]={0}; all(w.n[bm].ram,rf_[min(f,NT)],dk); string o; char e[40]; int z=0; for(int k=0;k<2048&&z<12;k++) if(dk[k]){ sprintf(e," %03X:%02X/%02X",k,rf_[f][k],w.n[bm].ram[k]); o+=e; z++; } printf("   [%.0fs] machine %c parts after %d, at %d:%s\n",el(),MT[bm],lastgood,f,o.c_str()); }
  } _exit(0); } while(wait(0)>0);
 printf("episodes %ld frames %ld furthest %d of %d\n",(long)S->ep,(long)S->fr,S->top*BK,FE); if(!S->done&&S->top>0){ vector<u8> r=chain(P[S->top*KP].nd); string fn=string(v[6])+".part"; FILE*g=fopen(fn.c_str(),"wb"); fwrite(r.data(),1,r.size(),g); fclose(g); printf("part %s\n",fn.c_str()); } }
