// Builds the movie: prefix from power-on, then the long period under steering. Every piece is played on the emulator
// and compared with the model. usage: run ROM crash-table outdir  (resumes from outdir/ck.bin)
#include "endgame.hpp"
#include "guess.hpp"
#ifdef FAST // -DFAST -I build: played with the fast core (src/fast.hpp); the finished movie is checked by the plain one
#include "fast.hpp"
#define PLAY(n,b) fast_frame(n,b)
#else
#define PLAY(n,b) (n).frame_run(b)
#endif
#include <chrono>
#include <string>
#include <unistd.h>
typedef int64_t i64;
struct Track { long pieces,types[7],clears[5],rer,frames,lines; };           // since the anchor A0
struct Ck { Nes n; Track t; Nes a0,a,start; long kbase; int K; double I[7],Ir,I2,I3; long offA0,offA,offE,offEnd; long lagAt[441],lagEnd; int gated; double lage; long m; Track tE; long inlen; int stage; long a0len; int minmar; long marh[64]; u8 marl[256]; u64 h; Nes p0; }; // h: hash of all inputs since power-on, goes back with K; p0: the machine at power-on
static Ck K; static FILE*fin; static std::string dir;
static inline u64 mix(u64 h,u8 b){ h=(h+b+1)*0x9E3779B97F4A7C15ull; return h^h>>32; } // one changed input always changes it
static void out(u8 b){ fputc(b,fin); K.inlen++; K.h=mix(K.h,b); }
static GuessOut GO; // states for tools/pverify, every GSTEP pictures
static void fr(u8 b){ PLAY(K.n,b); out(b); GO.put(K.inlen,K.n); }
static long savedlen=0; static void save(){ savedlen=K.inlen; fflush(fin); std::string t=dir+"/ck.tmp"; FILE*f=fopen(t.c_str(),"wb"); fwrite(&K,sizeof K,1,f); fclose(f); rename(t.c_str(),(dir+"/ck.bin").c_str()); }
static void cut(){ if(K.inlen<savedlen) save(); fflush(fin); if(ftruncate(fileno(fin),K.inlen)) exit(1); } // first the checkpoint, then the inputs: after a kill they always fit
static bool eqn(const Nes&a,const Nes&b){ static Nes x,y; memcpy((void*)&x,&a,sizeof x); memcpy((void*)&y,&b,sizeof y); x.viol=y.viol=0; x.viol_pc=y.viol_pc=0; return !memcmp((void*)&x,(void*)&y,sizeof x); }
// in.bin has at least K.inlen inputs and the first K.inlen are the ones that K was played with
static bool hash_ok(){ if(fin) fflush(fin); FILE*f=fopen((dir+"/in.bin").c_str(),"rb"); if(!f) return false; u64 h=0; long k=0; int b; while(k<K.inlen&&(b=fgetc(f))!=EOF){ h=mix(h,b); k++; } fclose(f); return k==K.inlen&&h==K.h; }
// before a loop is reported: in.bin from power-on, without a bad event, through the loop's start to exactly the state in memory
static bool replay_ok(){ fflush(fin); FILE*f=fopen((dir+"/in.bin").c_str(),"rb"); if(!f) return false; static Nes n; n=K.p0; n.viol=0; const char*e=0; long k=0; for(;k<K.inlen&&!e;k++){ if(k==K.offA&&!eqn(n,K.a)) e="another state at the start of the loop"; int b=fgetc(f); if(b==EOF){ e="the file is too short"; break; } PLAY(n,b); if(n.viol&~V_LATEOAM) e="bad event"; } if(!e&&fgetc(f)!=EOF) e="the file is too long"; fclose(f); if(!e&&!eqn(n,K.n)) e="another state at the end";
  if(e) printf("replay of in.bin from power-on: WRONG at picture %ld: %s\n",k,e); else printf("replay of in.bin from power-on: %ld pictures, no bad event, same states at the start and at the end of the loop as in memory\n",k); return !e; }
static bool same(const GS&a,const GS&b){ return a.b==b.b&&a.cur==b.cur&&a.next==b.next&&a.cnt==b.cnt&&a.id==b.id&&a.ri==b.ri&&a.fc==b.fc&&a.lv==b.lv&&a.lo==b.lo&&a.hi==b.hi; }
// margin of a lock: how many cycles the interrupt could come earlier or later during scoring without changing the outcome
// (up to `cap`), taking the worse of the two rules for interrupts after a taken branch
static int margin(const GS&g,const Move&m,const Path&P,int need=0){ const int cap=20; static Nes c,q; int worst=cap; int save=Nes::brq; int j; spawn_after(P.n,m.y,m.lines,g.fc,&j); GS e=g; apply(e,m);
  for(int r=0;r<2&&worst>=0;r++){ Nes::brq=r; c=K.n; for(int i=1;i<=j;i++) PLAY(c,i<=P.n?P.in[i-1]:0); // ends inside or after the scoring frame
    auto ok=[&](int z){ q=c; q.fs+=3*(i64)z; q.set_ev(); q.viol=0; for(int i=j;i<m.S;i++){ PLAY(q,0); if(q.viol&~V_LATEOAM) return false; } GS r=gs_of(q.ram); return q.ram[0x68]==1&&same(r,e); };
    if(!ok(0)){ worst=-1; break; } if(need&&(!ok(need)||!ok(-need))){ worst=0; break; } for(int z=1;z<=worst;z++) if(!ok(z)||!ok(-z)){ worst=z-1; break; } }
  Nes::brq=save; return worst; }
static bool playmove(const GS&g,const Move&m,const Path&P){ GS e=g; bool rr; apply(e,m,&rr); for(int i=0;i<m.S;i++) fr(i<P.n?P.in[i]:0);
  GS r=gs_of(K.n.ram); if(K.n.ram[0x68]!=1||!same(r,e)||(K.n.viol&~V_LATEOAM)){ printf("MISMATCH frame %u viol %X@%04X lag %04X lines %d level %d state %d\n",K.n.frame,K.n.viol,K.n.viol_pc,K.n.lag_pc,m.lines,r.lv,K.n.ram[0x68]); return false; }
  K.t.pieces++; K.t.types[TYPEOF[e.cur]]++; K.t.clears[m.lines]+=m.lines>0; K.t.lines+=m.lines; K.t.rer+=rr; K.t.frames+=m.S; return true; }
static Planner PL; static std::vector<std::pair<double,Move>> R;
static int THR=12, MINM=10; static int salt=0; static u32 prs=1; static double noise(){ prs=prs*1664525u+1013904223u; return (prs>>16)/65536.0; }
static void shake(){ if(!salt) return; for(auto&q:R) if(q.first>-1e5) q.first+=noise()*(4+3*salt); std::sort(R.begin(),R.end(),[](auto&a,auto&b){return a.first>b.first;}); }
 static long marL[256][22];
static bool autopiece(const Ctl&c){ GS g=gs_of(K.n.ram); Path P,B; bool dz=g.lv>=150&&g.lv<=190, top=g.lv>=245;
  bool hz=g.lv>=164&&g.lv<=185; PL.W=hz?200:c.ndel>1?300:30; PL.D=hz?6:4; Move m; int lastm=99;
  
  if(top){ // every lock counts here: take the best-ranked move that has a safe setting of box and drop points
    if(!PL.plan(g,c,R,[](Move&){return 0;})) { printf("no move: level %d frame %u lines %02X%02X cur %d next %d y %d state %d cands %zu\n",g.lv,K.n.frame,g.hi,g.lo,g.cur,g.next,K.n.ram[0x61],K.n.ram[0x68],PL.first.size()); for(int y=0;y<20;y++) printf("%03X ",g.b.r[y]); puts(""); return false; } shake(); bool hid=K.n.ram[0xDF]; int bm=-2; double lead=R[0].first;
    for(size_t i=0;i<R.size()&&i<30&&bm<THR;i++){ if((i>=4&&bm>=MINM)||R[i].first<lead-60) break; Move t=R[i].second; int lv2=g.lv; if(t.lines){ GS e=g; apply(e,t); lv2=e.lv; }
      for(int v=0;v<4&&bm<20;v++){ bool wanthid=(lv2!=254)^(v>>1), hold=(lv2==253)^(v&1); run_path(g,t.o,t.x,t.delay,P); if(hold&&(gravity(g.lv)>1||!add_hold(P))) continue; if(wanthid!=hid) P.in[0]|=bSel; int q=margin(g,t,P,MINM); if(getenv("DBG")&&i<6) printf("%s%d%c%c:%d",v?" ":(printf("\nT%d/%d/%d",TYPEOF[g.cur],(int)i,(int)(K.n.slack%6)),"L"),v?(int)t.lines:lv2,wanthid?'h':'s',hold?'D':'-',q); if(q>bm){ bm=q; B=P; m=t; } } }
    if(bm<MINM) return false; lastm=bm; P=B; }
  else { static std::vector<std::pair<Move,int>> mm;
    for(int thr=THR;;thr=MINM){ mm.clear();
      bool ok=PL.plan(g,c,R,[&](Move&m)->int{ if(!dz) return 0; run_path(g,m.o,m.x,m.delay,P); int q=margin(g,m,P,MINM); if(q<20&&gravity(g.lv)==1&&add_hold(P)){ int q2=margin(g,m,P,MINM); if(q2>q){ q=q2; m.hold=1; } } mm.push_back({m,q}); return q>=thr?1:-1; });
      if(ok&&(R[0].first>-1e5||(thr<=MINM&&!hz))) break; if(thr<=MINM) return false; }
    shake(); m=R[0].second; if(m.lines&&dz) for(auto&q:mm) if(!memcmp(&q.first,&m,sizeof m)) lastm=q.second;
    run_path(g,m.o,m.x,m.delay,P); if(m.hold) add_hold(P); if(!K.n.ram[0xDF]||(K.stage==2&&K.t.pieces==3)) P.in[0]|=bSel; } // piece 3 after the anchor: show the box once, so that its leftovers agree
  if(lastm<99){ K.marh[lastm+1]++; K.minmar=std::min(K.minmar,lastm); K.marl[g.lv]=std::min(K.marl[g.lv],(u8)(lastm+1)); }
  return playmove(g,m,P); }
static void press(u8 b){ fr(b); for(int i=0;i<3;i++) fr(0); }

// ---- steering
static long CYC=32, NP, NL; static long TT[7],TC[5]; static long RT; // totals wanted for the loop
static int left15(GS g){ int l=g.lv,k=0; while(g.lv==l&&k<900){ line1(g); k++; } return k; } // lines until the level changes
static bool on_orbit(const GS&g0){ GS g=g0; for(int i=0;i<563200;i++) line1(g); return g.lo==g0.lo&&g.hi==g0.hi&&g.lv==g0.lv; }
static double clip(double x,double a){ return x>a?a:x<-a?-a:x; }
static long goalF(){ return K.m*65536; } static long goalR(){ long r=((-2*K.m)%32767+32767)%32767; double nat=0.2525*NP; long k=lround((nat-r)/32767.0); if(k<0) k=0; return r+k*32767; }
static double natural(long rem){ return rem>2150? 37.3*(rem-2150)+2150*62.0 : rem*62.0; }
static double env(const char*n,double d){ const char*s=getenv(n); return s?atof(s):d; }
static double gbias=env("GB",0), glearn=env("GLEARN",-1.2), lsign=env("LSIGN",3), lclip=env("LCLIP",120); static int maxg=env("MAXG",600); // weight of doubles at high levels: learned from failed tries at the gate
static double lagerr(long rem){ long i=std::min(439L,rem/100); double u=(rem-100*i)/100.0; double ex=K.lagEnd-(K.lagAt[i]*(1-u)+K.lagAt[i+1]*u); double e=(double)K.n.lag_n-K.a0.lag_n+ex; e=fmod(e,256); if(e>=128) e-=256; if(e<-128) e+=256; return e; }
static void steer(Ctl&c,const GS&g){ long p=K.t.pieces,rem=NP-p; double x=(double)p/NP;
  if(rem>42000||!K.m) K.m=(long)ceil((K.t.frames+natural(rem)+20000)/65536.0); double kk=rem<1500?3:1; bool hz=g.lv>=160&&g.lv<=186, top=g.lv>=245;
  for(int i=0;i<7;i++){ double e=TT[i]*x-K.t.types[i]; if(!hz&&!top) K.I[i]=clip(K.I[i]+0.0003*e,25); c.lam[i]=hz?0:clip(0.6*kk*e+K.I[i],top?8:30); }
  double er=goalR()*x-K.t.rer; if(!hz&&!top) K.Ir=clip(K.Ir+0.0001*er,15); c.mu=hz?0:clip(0.25*kk*er+K.Ir,top?5:20);
  double e2=TC[2]*x-K.t.clears[2],e3=TC[3]*x-K.t.clears[3]; if(!hz&&!top){ K.I2=clip(K.I2+0.0005*e2,60); K.I3=clip(K.I3+0.003*e3,150); } c.clr[2]=hz?0:clip(1.0*kk*e2+K.I2,rem<2150?150:60); c.clr[3]=hz?0:clip(8*kk*e3+K.I3,rem<2150?300:150); c.clr[4]=TC[4]>K.t.clears[4]?clip(60*(TC[4]*x-K.t.clears[4]),300):-400;
  if(g.lv>=254||(g.lv==253&&(g.lo&15)>=8)){ static const double w[7]={20,20,6,-15,-20,-12,-12}; for(int i=0;i<7;i++) c.lam[i]+=w[i]; }
  if(rem<1500&&K.t.clears[3]>=TC[3]) c.clr[3]=-300;
  // overrun frames: main-loop turns are counted in $85, so their number must be 0 mod 256 over the loop
  if(rem>44000&&rem<=88000&&rem%100==0) K.lagAt[(rem-44000)/100]=K.n.lag_n; if(rem==44000) K.lagEnd=K.n.lag_n;
  if(rem<44000&&rem>2200){ K.lage=lagerr(rem); if(!K.gated&&g.lv>=187&&g.lv<245) c.clr[2]+=clip(lsign*K.lage,lclip); }
  if(K.gated==1&&g.lv>=187) c.clr[2]+=gbias;
  c.ndel=1; c.skap=0; double need=goalF()-K.t.frames-natural(rem);
  if(rem<41000&&g.lv<=8&&need>16000){ c.ndel=100; c.sdes=170; c.skap=0.5; } else if(rem<2150){ c.ndel=40; c.sdes=clip((double)(goalF()-K.t.frames)/rem,250); c.skap=rem<1000?1.5:0.6; } }
static int maxrow(){ GS g=gs_of(K.n.ram); int h=0; while(h<20&&!g.b.r[h]) h++; return 20-h; }
static void rawplay(const std::vector<Move>&mv,bool&ok){ ok=true; for(auto&m:mv){ GS g=gs_of(K.n.ram); Path P; run_path(g,m.o,m.x,m.delay,P); if(!P.ok||P.y!=m.y||P.n!=m.L){ printf("endgame path differs\n"); ok=false; return; } if(!playmove(g,m,P)){ ok=false; return; } } }
static int diffstate(const Nes&a,const Nes&b,bool pr){ int d=0; auto cmp=[&](const char*nm,const void*x,const void*y,size_t n){ for(size_t i=0;i<n;i++) if(((u8*)x)[i]!=((u8*)y)[i]){ d++; if(pr) printf("  differs: %s+%03zX %02X/%02X\n",nm,i,((u8*)x)[i],((u8*)y)[i]); } };
#define CM(f) cmp(#f,&a.f,&b.f,sizeof a.f)
  CM(ram);CM(vram);CM(pal);CM(oam);CM(ctrl);CM(mask);CM(vbl);CM(oamaddr);CM(fx);CM(w);CM(rbuf);CM(ppudb);CM(v);CM(t);CM(odd);CM(mctl);CM(mchr0);CM(mchr1);CM(mprg);CM(msh);CM(mcnt);CM(bank0);CM(bank1);CM(strobe);CM(sh1);CM(sh2);CM(pad);CM(apu);CM(dmc_on);CM(dmc_left);CM(dmc_next);CM(evk);CM(a);CM(x);CM(y);CM(s);CM(p);CM(pc);
  i64 fb=(i64)(b.fs-3*b.cyc),f0=(i64)(a.fs-3*a.cyc); if(f0!=fb){ d++; if(pr) printf("  differs: picture position relative to the CPU by %lld dots\n",(long long)(fb-f0)); } if((a.cyc^b.cyc)&1){ d++; if(pr) puts("  differs: CPU cycle parity"); } if((a.nmi_at==NEVER)!=(b.nmi_at==NEVER)){ d++; if(pr) puts("  differs: pending interrupt"); } return d; }
int main(int c,char**v){ if(!load_rom(v[1])) return 1; game_init(); Nes::brq=(int)env("BRQ",0); Nes::parx=(int)env("PARX",0); // branch rule and sprite-copy parity of the console that the movie is for
  if(getenv("THR")) THR=atoi(getenv("THR")); if(!load_dt(v[2])){ puts("no crash table"); return 1; } build_xc(18); dir=v[3]; GO.open((dir+"/guess.bin").c_str()); long limit=1L<<60; if(getenv("LIMIT")) limit=atol(getenv("LIMIT")); if(c>4) CYC=atol(v[4]);
  NP=44000*CYC; NL=17600*CYC; { static const int q[7]={9,9,6,8,6,9,8}; for(int i=0;i<7;i++) TT[i]=800*q[i]*CYC; } // full loop: multiples of 25,600; sum 55*800*CYC = 44,000*CYC
  // also: the game's total of 'garbage' (0,1,2,4 per kind of clear) must come back: doubles + 2 triples + 4 tetrises = 0 mod 256
  if(CYC==32){ TC[2]=99840; TC[3]=2560; TC[4]=0; } else { TC[2]=(3125*CYC+128)/256*256; TC[3]=(80*CYC+64)/128*128; TC[4]=0; } TC[1]=NL-2*TC[2]-3*TC[3]-4*TC[4];
  Nes&n=K.n; FILE*f=fopen((dir+"/ck.bin").c_str(),"rb");
  if(f&&fread(&K,sizeof K,1,f)==1){ fclose(f); if(!hash_ok()){ puts("REFUSED: in.bin does not hold the inputs that led to the state in ck.bin"); return 9; } fin=fopen((dir+"/in.bin").c_str(),"r+b"); if(!fin||ftruncate(fileno(fin),K.inlen)) return 1; savedlen=K.inlen; fseek(fin,0,SEEK_END); printf("resume stage %d pieces %ld\n",K.stage,K.t.pieces); }
  else { if(f){ puts("REFUSED: ck.bin has another size (written by an older builder?)"); return 9; } memset(&K,0,sizeof K); K.minmar=99; memset(K.marl,255,256); fin=fopen((dir+"/in.bin").c_str(),"wb"); n.power(0,0); K.p0=n;
    while(n.ram[0xC0]!=1) press(bStart); for(int i=0;i<20;i++) fr(0); while(n.ram[0xC0]!=2) press(bStart); for(int i=0;i<10;i++) fr(0); for(int i=0;i<3;i++) press(bD); while(n.ram[0xC0]!=3) press(bStart); for(int i=0;i<10;i++) fr(0);
    for(int i=0;i<8;i++) press(bR); fr(bA); fr(bA|bStart); while(n.ram[0xC0]!=4||n.ram[0xA7]!=2) fr(0);
    printf("start level %d, music type %d\n",n.ram[0x64],n.ram[0xC2]); fr(0); fr(bSel); fr(0); u8 c0=n.ram[0x1A]; fr(bD); while(n.ram[0x1A]==c0) fr(0); n.viol=0; K.stage=1; save(); }
  enum{HN=200}; std::vector<Ck> hist(HN); long hn=0,failat=-1; int hc=0,tries=0; long backs=0; auto t0=std::chrono::steady_clock::now(); long np=0; Ctl ctl; int mh=0; long tried=0;
  auto report=[&](){ double s=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count(); printf("stage %d pieces %ld frames %ld level %d lines %ld maxh %d minmargin %d clears %ld %ld %ld %ld rer %ld (sched %.0f) type dev",K.stage,K.t.pieces,K.t.frames,n.ram[0x64],K.t.lines,mh,K.minmar,K.t.clears[1],K.t.clears[2],K.t.clears[3],K.t.clears[4],K.t.rer,(double)goalR()*K.t.pieces/NP); for(int i=0;i<7;i++) printf(" %.0f",K.t.types[i]-(double)TT[i]*K.t.pieces/NP); printf(" c2 %.0f c3 %.1f fr %.0f",K.t.clears[2]-(double)TC[2]*K.t.pieces/NP,K.t.clears[3]-(double)TC[3]*K.t.pieces/NP,goalF()-K.t.frames-natural(NP-K.t.pieces)); printf(" overrun err %.0f",K.lage); printf(" m %ld backed up %ld %.0fs\n",K.m,backs,s); fflush(stdout); mh=0; };
  if(getenv("SALT")){ int q=atoi(getenv("SALT")); salt=1+q%3; prs=q*7919u+77; failat=60; tries=0; } // a retry plays its first pieces differently
  while(np<limit){ GS g=gs_of(n.ram); mh=std::max(mh,maxrow());
    if(K.stage==1&&g.lv==15&&K.t.pieces>1000){ int l=left15(g); if(l<=100&&l>=60&&on_orbit(g)&&maxrow()<=6){ // look for an empty board: the anchor A0
        Goal G; memset(&G,0,sizeof G); G.any=true; std::vector<std::vector<EStep>> sts; std::vector<Move> mv; bool done=false; for(int k=6;k<=30&&!done;k++){ G.n=k; if((popb(g.b)+4*k)%10) continue; for(unsigned sd=0;sd<3&&!done;sd++) if(esearch(g,G,2000,sts,sd)) for(auto&st:sts) if(!done&&etime(g,G,st,mv,sd)) done=true; }
        if(done){ bool ok; rawplay(mv,ok); if(!ok){ save(); return 3; } printf("anchor: empty board after %zu pieces, frame %u, lines %02X%02X, level %d, %d lines left in the level\n",mv.size(),n.frame,n.ram[0x71],n.ram[0x70],n.ram[0x64],left15(gs_of(n.ram)));
          K.start=n; K.a0=n; memset(&K.t,0,sizeof K.t); K.offA0=K.inlen; K.stage=2; K.K=14; save(); continue; } } }
    if(K.stage==2){ static Ck gate; static int gt=0; long rem=NP-K.t.pieces;
      if(!K.gated&&rem<=3000&&g.lv>=200){ K.gated=1; gate=K; FILE*q=fopen((dir+"/gate.bin").c_str(),"wb"); fwrite(&K,sizeof K,1,q); fclose(q); printf("gate: last passage of the high levels, level %d, %ld pieces left, overrun error %.0f\n",g.lv,rem,lagerr(rem)); fflush(stdout); }
      if(K.gated==1&&g.lv<200){ if(!gt&&!gate.stage){ FILE*q=fopen((dir+"/gate.bin").c_str(),"rb"); if(!q||fread(&gate,sizeof gate,1,q)!=1) return 7; fclose(q); }
        int dl=(u8)((n.ram[0x85]-n.ram[0xB1])-(K.a0.ram[0x85]-K.a0.ram[0xB1])); bool st=!memcmp(n.ram+0x1C0,K.a0.ram+0x1C0,0x32); gt++; printf("gate try %d, weight %.0f, doubles %ld: overrun count off by %d, stack leftovers %s (%02X %02X %02X %02X %02X %02X %02X)\n",gt,gbias,K.t.clears[2]-gate.t.clears[2],(i8)dl,st?"agree":"differ",n.ram[0x1EB],n.ram[0x1EC],n.ram[0x1ED],n.ram[0x1EE],n.ram[0x1EF],n.ram[0x1F0],n.ram[0x1F1]); fflush(stdout);
        if(!dl&&st){ K.gated=2; salt=0; tries=0; MINM=10; save(); } else { gbias=clip(gbias+glearn*(i8)dl,250); if(gt>=maxg) return 8; int mm=0; (void)mm; K=gate; hc=0; hn=0; failat=1L<<40; tries=0; MINM=10; salt=1+gt%4; prs=gt*7919u+13; cut(); fseek(fin,0,SEEK_END); continue; } } }
    if(K.stage==2&&K.t.pieces==K.K&&!K.offA){ K.a=n; K.offA=K.inlen; }
    if(K.stage==2&&NP-K.t.pieces<=85&&NP-K.t.pieces>=20&&(NP-K.t.pieces)%2==0){ long rem=NP-K.t.pieces; Goal G; G.any=false; G.n=rem; for(int i=0;i<7;i++) G.rem[i]=TT[i]-K.t.types[i]; G.c2=TC[2]-K.t.clears[2]; G.c3=TC[3]-K.t.clears[3]; G.c4=TC[4]-K.t.clears[4]; GS a0=gs_of(K.a0.ram); G.cur=a0.cur; G.next=a0.next; G.F=goalF()-K.t.frames; G.rer=goalR()-K.t.rer;
      printf("endgame: %ld pieces left, types",rem); for(int i=0;i<7;i++) printf(" %d",G.rem[i]); printf(" doubles %d triples %d tetrises %d frames %ld rerolls %d\n",G.c2,G.c3,G.c4,G.F,G.rer); fflush(stdout);
      std::vector<std::vector<EStep>> sts; std::vector<Move> mv; save(); int nt=0,found=0;
      static Ck keep; keep=K; for(unsigned sd=0;sd<6;sd++){ if(!esearch(g,G,sd<3?1500:6000,sts,sd)) continue; for(auto&st:sts){ found++; if(nt>=60) break; for(unsigned se=0;se<4;se++){ if(!etime(g,G,st,mv,se)) break; nt++; bool ok; rawplay(mv,ok); GS e=gs_of(n.ram); if(CYC!=32&&(e.hi&15)==(a0.hi&15)) e.hi=a0.hi; // a short run cannot bring the hundreds counter back
            if(!ok||!same(e,a0)) printf("  position differs: ok %d board %d cur %d/%d next %d/%d cnt %d/%d ri %d/%d fc %d/%d lv %d/%d lines %02X%02X/%02X%02X\n",ok,e.b==a0.b,e.cur,a0.cur,e.next,a0.next,e.cnt,a0.cnt,e.ri,a0.ri,e.fc,a0.fc,e.lv,a0.lv,e.hi,e.lo,a0.hi,a0.lo);
            if(ok&&same(e,a0)){ printf("same game position as the anchor after %ld pieces, %ld frames, %ld rerolls\n",K.t.pieces,K.t.frames,K.t.rer); K.offE=K.inlen; K.tE=K.t; fflush(fin); std::vector<u8> in(K.offA-K.offA0); FILE*q=fopen((dir+"/in.bin").c_str(),"rb"); fseek(q,K.offA0,SEEK_SET); if(fread(in.data(),1,in.size(),q)!=in.size()) return 4; fclose(q); hc=0; for(u8 b:in) fr(b); K.offEnd=K.inlen;
              int d=diffstate(K.a,n,true); printf("differences to the first pass: %d; loop frames %ld, violations %X\n",d,K.offEnd-K.offA,n.viol); bool good=d==0; if(CYC!=32){ good=true; Nes z=n; for(int i=0;i<0x100;i++) if(i==0x71||i==0x51||(i>=0xD8&&i<=0xDB)) z.ram[i]=K.a.ram[i]; for(int i=0x3F0;i<0x3FE;i++) z.ram[i]=K.a.ram[i]; memcpy(z.vram,K.a.vram,2048); if(diffstate(K.a,z,false)) good=false; }
              if(good){ puts("closed in memory, file not yet replayed"); fflush(stdout); if(!hash_ok()||!replay_ok()){ puts("REFUSED: the search closed, but in.bin does not play like that"); return 9; } K.stage=3; save(); printf("%s: prefix %ld frames, loop %ld frames (%ld..%ld)\n",CYC==32?"LOOP CLOSED":"dry run closed except for the long counters",K.offA,K.offEnd-K.offA,K.offA,K.offEnd); goto end; } }
            K=keep; cut(); fseek(fin,0,SEEK_END); } } }
      printf("  not closed here: %d orders found, %d timings tried\n",found,nt); }
    if(K.stage==2&&NP-K.t.pieces<=15){ puts("ran past the end without closing"); return 5; }
    if(K.stage==2) steer(ctl,g); else { ctl=Ctl(); if(g.lv>=254){ static const double w[7]={20,20,6,-15,-20,-12,-12}; for(int i=0;i<7;i++) ctl.lam[i]=w[i]; } }
    hist[hn%HN]=K; hn++; if(hc<HN) hc++;
    if(!autopiece(ctl)){ if(!tries||hn-1>failat){ failat=hn-1; tries=0; } tries++; backs++; { int want=std::max(5,10-tries/30); if(want<MINM) printf("note: threshold lowered to %d at level %d frame %u\n",want,g.lv,n.frame); MINM=want; } if(tries>300){ printf("STOP: no line of play with a margin of %d cycles found: level %d frame %u lines %02X%02X\n",MINM,g.lv,n.frame,g.hi,g.lo); save(); report(); return 6; }
      int d=std::min(1+tries/3,hc-1); if(getenv("DBG")) printf("\nback %d from level %d lines %02X%02X, attempt %d\n",d,g.lv,g.hi,g.lo,tries); hn=hn-1-d; hc=hc-1-d; K=hist[hn%HN]; salt=1+tries/20; prs=tries*7919u+K.n.frame; cut(); fseek(fin,0,SEEK_END); continue; }
    if(salt&&hn>failat+1){ salt=0; tries=0; MINM=10; } np++;
    if(K.t.pieces%(CYC>4?10000:5000)==0||(K.stage==2&&NP-K.t.pieces<2300&&K.t.pieces%200==0)) report(); if(np%20000==0) save(); if(K.stage==2&&NP-K.t.pieces==3000){ if(!K.gated) save(); if(!K.gated&&system(("cp "+dir+"/ck.bin "+dir+"/late.bin").c_str())) return 1; } }
end:
  printf("margins:"); for(int i=0;i<64;i++) if(K.marh[i]) printf(" %d:%ld",i-1,K.marh[i]); puts(""); printf("smallest margin by level:"); for(int i=0;i<256;i++) if(K.marl[i]<255) printf(" %d:%d",i,K.marl[i]-1); puts(""); save(); }
