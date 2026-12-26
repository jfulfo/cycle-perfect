// tools/verify.cpp in parallel: the same check and the same text. The movie is cut at the guessed states in GUESS. Each segment is played by the plain core of
// emulator/nes.hpp: the first from the real power-on, every other one from its guess. The guesses count for nothing until the joins are checked: a segment must END in
// exactly the state the next one started from, every byte of Nes, the absolute cycle count and all counters included (only viol and viol_pc are left out: viol is
// cleared after every picture, as in verify, and what happened is collected). By induction every segment then started from the state of the serial replay.
// usage: pverify THREADS GUESS ROM in.bin A END [align fill brq [trace every [par vbl [block]]]]     STATES=file SEG=n: also write the states one picture before each cut of ../tools/pack.cpp
#include "guess.hpp"
#include <thread>
#include <atomic>
#include <mutex>
#include <map>
static void flat(const Nes&n,std::vector<unsigned char>&o){ // as in verify.cpp
  auto put=[&](const void*p,size_t k){ const unsigned char*q=(const unsigned char*)p; o.insert(o.end(),q,q+k); };
  put(n.ram,2048);put(n.vram,2048);put(n.pal,32);put(n.oam,256);put(&n.ctrl,1);put(&n.mask,1);put(&n.vbl,1);put(&n.oamaddr,1);put(&n.fx,1);put(&n.w,1);put(&n.rbuf,1);put(&n.ppudb,1);put(&n.v,2);put(&n.t,2);put(&n.odd,1);
  put(&n.mctl,1);put(&n.mchr0,1);put(&n.mchr1,1);put(&n.mprg,1);put(&n.msh,1);put(&n.mcnt,1);put(&n.strobe,1);put(&n.sh1,1);put(&n.sh2,1);put(&n.pad,1);put(n.apu,0x18);put(&n.dmc_on,1);put(&n.dmc_left,2);
  put(&n.a,1);put(&n.x,1);put(&n.y,1);put(&n.s,1);put(&n.p,1);put(&n.pc,2);put(&n.evk,1); long long rel=(long long)(n.fs-3*n.cyc); put(&rel,8); unsigned char par=(n.cyc^Nes::parx)&1; put(&par,1); long long nm=n.nmi_at==NEVER?-1:(long long)(n.nmi_at-n.cyc); put(&nm,8); unsigned char recent=(n.cyc-n.mlast)<3; put(&recent,1); }
struct Seg{ bool done=false; long k0,k1,played=0; Nes s,e; unsigned u=0; bool lr=false; long badk=0; unsigned badv=0,badpc=0; long lines=0,pieces=0; long hist[256]={0}; bool hasA=false; std::vector<unsigned char> sa; unsigned long long cA=0; std::map<long,unsigned long long> ps; std::vector<std::pair<long,std::string>> trace; };
static std::vector<u8> in; static long A,E,every,blk; static std::vector<long> cuts; static GuessOut SO; static std::mutex mu;
static void power(Nes&n,int fill,int al,int vb){ n.power(fill,al); n.vbl=vb; }
static void play(Seg&g){ static thread_local Nes n; memcpy((void*)&n,&g.s,sizeof n); long k=g.k0; int pl=-1,pp=-1; if(k>=A){ pl=(n.ram[0x70]>>4)*10+(n.ram[0x70]&15); pp=n.ram[0x1A]; } size_t cut=std::lower_bound(cuts.begin(),cuts.end(),k+1)-cuts.begin();
  while(k<g.k1){ int b=in[k]; if((b&3)==3||(b&12)==12) g.lr=true; n.frame_run(b); k++; g.played++; g.u|=n.viol; if(n.viol&~(unsigned)V_LATEOAM){ g.badk=k; g.badv=n.viol; g.badpc=n.viol_pc; break; } n.viol=0;
    if(k>A){ int p=n.ram[0x1A],lo=(n.ram[0x70]>>4)*10+(n.ram[0x70]&15); g.lines+=(lo-pl+100)%100; pl=lo; g.pieces+=(p-pp)&255; pp=p; g.hist[n.ram[0x64]]++; }
    if(k==A){ flat(n,g.sa); g.hasA=true; g.cA=n.cyc; pl=(n.ram[0x70]>>4)*10+(n.ram[0x70]&15); pp=n.ram[0x1A]; }
    if(blk){ unsigned long long h=1469598103934665603ull^k; for(int i=0x400;i<0x4C8;i++) h=(h^n.ram[i])*1099511628211ull; for(int i:{0x17,0x18,0x1A,0x60,0x61,0x62,0x64,0x70,0x71,0xBF,0xC0}) h=(h^n.ram[i])*1099511628211ull; g.ps[(k-1)/blk]+=h^(h>>29); }
    if(every&&k%every==0){ unsigned h=0; for(int i=0;i<2048;i++) h=h*31+n.ram[i]; char s[99]; sprintf(s,"T %ld cycle %llu ram %08X\n",k,(unsigned long long)n.cyc,h); g.trace.push_back({k,s}); }
    if(cut<cuts.size()&&cuts[cut]==k){ std::lock_guard<std::mutex> l(mu); SO.at(cut,k,n); cut++; } }
  n.viol=0; n.viol_pc=0; memcpy((void*)&g.e,&n,sizeof n); g.done=true; }
int main(int c,char**v){ if(c<7||!load_rom(v[3])) return 1; int T=atoi(v[1]); FILE*f=fopen(v[4],"rb"); if(!f) return 1; A=atol(v[5]); E=atol(v[6]); int al=c>7?atoi(v[7]):0,fill=c>8?atoi(v[8]):0; Nes::brq=c>9?atoi(v[9]):0; every=c>10?atol(v[10]):0; Nes::parx=c>11?atoi(v[11]):0; int vb=c>12?atoi(v[12]):0; blk=c>13?atol(v[13]):0;
  if(E<=vb||A<=vb||A>=E){ puts("REFUSED: A and END do not fit"); return 2; } in.resize(E); if(fread(in.data(),1,E,f)!=(size_t)E){ puts("REFUSED: the movie is shorter than END"); return 2; } fclose(f);
  if(getenv("STATES")){ long S=getenv("SEG")?atol(getenv("SEG")):60000; for(long k=S;k<A;k+=S) cuts.push_back(k-1); for(long k=A;k<E;k+=S) cuts.push_back(k-1); std::sort(cuts.begin(),cuts.end()); if(!SO.open(getenv("STATES"))) return 1; }
  std::vector<Rec> G=guesses(v[2],vb,E); size_t N=G.size()+1; std::vector<Seg> R(N); for(size_t i=0;i<N;i++){ Seg&g=R[i]; g.k0=i?(long)G[i-1].k:vb; g.k1=i+1<N?(long)G[i].k:E; if(i) memcpy((void*)&g.s,G[i-1].n,sizeof(Nes)); else power(g.s,fill,al,vb); g.s.viol=0; g.s.viol_pc=0; }
#ifdef TEST_START
  R[0].s.ram[0x7F0]^=1; // wrong on purpose
#endif
  std::atomic<size_t> nx(0); std::atomic<bool> stop(false); std::vector<std::thread> th; for(int t=0;t<T;t++) th.emplace_back([&]{ for(size_t i;!stop&&(i=nx++)<N;){
#ifdef TEST_SKIP
    if(i==TEST_SKIP) continue; // wrong on purpose
#endif
    play(R[i]); if(R[i].badk||(i+1<N&&memcmp(&R[i].e,&R[i+1].s,sizeof(Nes)))) stop=true; } }); for(auto&t:th) t.join();
  // ---- the check: from here on nothing is assumed about how the segments were played
  auto refuse=[&](const char*w,size_t i){ printf("REFUSED: %s (segment %zu of %zu, pictures %ld..%ld)\n",w,i+1,N,R[i].k0,R[i].k1); return 2; }; static Nes p; power(p,fill,al,vb); long played=0,at=vb;
  for(size_t i=0;i<N;i++) if(R[i].badk){ printf("bad event %X at frame %ld, pc %04X\n",R[i].badv,R[i].badk,R[i].badpc); return refuse("bad event",i); }
  for(size_t i=0;i+1<N;i++) if(R[i].done&&memcmp(&R[i].e,&R[i+1].s,sizeof(Nes))){ int d=0; for(size_t j=0;j<sizeof(Nes);j++) d+=((u8*)&R[i].e)[j]!=((u8*)&R[i+1].s)[j]; printf("%d bytes differ\n",d); return refuse("does not end in the state the next one started from",i); }
  if(memcmp(&R[0].s,&p,sizeof p)) return refuse("the first segment did not start from power-on",0);
  for(size_t i=0;i<N;i++){ if(!R[i].done) return refuse("not played",i); if(R[i].k0!=at||R[i].played!=R[i].k1-R[i].k0||R[i].played<=0) return refuse("pictures missing or played twice",i); at=R[i].k1; played+=R[i].played; } if(at!=E||played!=E-vb) return refuse("the movie is not covered",N-1);
  // ---- the sums, as verify prints them
  unsigned u=0; bool lr=false; long lines=0,pieces=0,hist[256]={0}; std::vector<unsigned char> sa,se; unsigned long long cA=0; int nA=0; std::map<long,unsigned long long> ps; std::map<long,std::string> tr; const Nes&n=R[N-1].e;
  for(auto&g:R){ u|=g.u; lr|=g.lr; lines+=g.lines; pieces+=g.pieces; for(int i=0;i<256;i++) hist[i]+=g.hist[i]; if(g.hasA){ nA++; sa=g.sa; cA=g.cA; } for(auto&q:g.ps) ps[q.first]+=q.second; for(auto&q:g.trace) tr[q.first]+=q.second; } if(nA!=1) return refuse("the start of the loop was not met exactly once",0);
  auto ti=tr.begin(); for(auto&q:ps){ long k=std::min((q.first+1)*blk,E); for(;ti!=tr.end()&&ti->first<k;++ti) fputs(ti->second.c_str(),stdout); printf("P %ld %016llX\n",k,q.second); } for(;ti!=tr.end();++ti) fputs(ti->second.c_str(),stdout);
  flat(n,se); int d=0; for(size_t i=0;i<sa.size();i++) if(sa[i]!=se[i]){ if(d++<40) printf("state byte %zu: %02X / %02X\n",i,sa[i],se[i]); } int lv=0; for(int i=0;i<256;i++) lv+=hist[i]>0;
  printf("align %d fill %02X branch rule %d parity %d flag %d: frames %ld (loop %ld), cycles in the loop %llu, lines %ld, pieces %ld, levels seen %d, frames whose work overran the interrupt %u, sample fetches %u, opposite directions pressed: %s, events %X\n",al,fill,Nes::brq,Nes::parx,vb,E,E-A,(unsigned long long)(n.cyc-cA),lines,pieces,lv,n.lag_n,n.dmcs,lr?"YES":"no",u);
  printf("state at %ld and %ld: %zu bytes, %d different -> %s\n",A,E,sa.size(),d,d?"NOT CLOSED":"IDENTICAL"); fprintf(stderr,"%zu segments, %zu joins equal over %zu bytes, %ld pictures, %d threads\n",N,N-1,sizeof(Nes),played,T); return d>0; }
