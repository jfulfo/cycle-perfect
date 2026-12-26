// How many different power-on positions of the picture are there for this program?
// The picture may stand at any of its 89,342 dots when the first instruction starts, with either parity of the sprite-copy cycles and the blank flag down or up.
// Each start is run with the movie, less its first 0, 1 or 2 bytes, whichever keeps the game in step. At each checkpoint, starts whose COMPLETE states are equal
// (with the same number of bytes left out) are joined and go on as one. usage: phases ROM in.bin RANDOMSTARTS CHECKPOINT...
#include "nes.hpp"
#include "flat.hpp"
#include <map>
#include <set>
#include <algorithm>
static std::vector<u8> in;
static void at(Nes&n,long p,int vbl){ n.power(0,0); n.cyc+=90000; n.mlast=NEVER-5; n.fs=3*n.cyc-p; static const long e[4]={240*341,241*341+1,261*341+1,261*341+339}; int k=0; while(k<4&&e[k]<=p) k++; if(k==4){ n.fs+=DOTS*LINES; k=0; } n.evk=k; n.vbl=vbl; n.boundary=0; n.set_ev(); }
struct S{ Nes n; int par,sh; long who,first; std::set<int> cls; };
int main(int c,char**v){ load_rom(v[1]); Nes::brq=0; long L=atol(v[c-1]); in.resize(L); FILE*f=fopen(v[2],"rb"); if(fread(in.data(),1,L,f)!=(size_t)L) return 1; int C=atoi(v[3]); std::vector<S*> A; u32 s=1; long T0=1000;
  static Nes R,n; R.power(0,0); for(long i=0;i<T0;i++) R.frame_run(in[i]); auto pos=[&](const Nes&a){ std::string t((const char*)a.ram+0x400,200); static const u8 z[]={0x17,0x18,0x1A,0x62,0x64,0x68,0x70,0x71,0x60,0x61,0xB1,0xB2,0xBF,0xC0}; for(u8 i:z) t+=(char)a.ram[i]; return t; }; std::string rp=pos(R);
  std::vector<long> P; for(long p=0;p<60;p++) P.push_back(p); for(long l:{239,240,241,242,260,261}) for(long d=0;d<341;d+=5) P.push_back(l*341+d); for(int k=0;k<C;k++){ s=s*1664525u+1013904223u; P.push_back((long)((u64)s*(DOTS*LINES)>>32)); }
  long lost=0,tot=0; int cl=0; long shc[3]={0}; for(long p:P) for(int par=0;par<2;par++) for(int vb=0;vb<2;vb++){ tot++; bool got=false; for(int sh=0;sh<3&&!got;sh++){ Nes::parx=par; at(n,p,vb); for(long i=sh;i<T0;i++) n.frame_run(in[i]); if(pos(n)==rp){ got=true; shc[sh]++; S*x=new S; x->n=n; x->par=par; x->sh=sh; x->who=1; x->first=p*4+par*2+vb; A.push_back(x); } } if(!got){ if(lost++<10) printf("  out of step after %ld pictures: position %ld (line %ld dot %ld) parity %d flag %d\n",T0,p,p/341,p%341,par,vb); } }
  printf("%ld starts; in step with 0/1/2 bytes left out: %ld/%ld/%ld; never in step: %ld\n",tot,shc[0],shc[1],shc[2],lost); long k=T0; (void)cl;
  auto join=[&]{ std::map<std::string,S*> M; std::vector<S*> B; for(S*x:A){ FS a; flat(x->n,a); std::string key((const char*)a.b.data(),a.b.size()); key+=(char)x->par; key+=(char)(x->n.cyc&1); auto it=M.find(key); if(it==M.end()){ M[key]=x; B.push_back(x); } else { it->second->who+=x->who; delete x; } } A.swap(B); std::map<std::string,int> G; for(S*x:A) G[pos(x->n)]++; printf("picture %ld: %zu different complete states, %zu different game positions; starts in each:",k,A.size(),G.size()); std::vector<long> w; for(S*x:A) w.push_back(x->who); std::sort(w.rbegin(),w.rend()); for(size_t i=0;i<w.size()&&i<40;i++) printf(" %ld",w[i]); puts(""); fflush(stdout); };
  join(); for(int a=4;a<c;a++){ long t=atol(v[a]); if(t<=k) continue; for(S*x:A){ Nes::parx=x->par; for(long i=k;i<t;i++) x->n.frame_run(in[i]); } k=t; join(); }
  if(A.size()>1){ FS a,b; flat(A[0]->n,a); std::map<std::string,int> D; for(size_t j=1;j<A.size();j++){ flat(A[j]->n,b); for(size_t i=0;i<a.b.size();i++) if(a.b[i]!=b.b[i]) D[a.nm[i]]++; } printf("bytes in which the remaining states differ from the first:"); for(auto&d:D) printf(" %s:%d",d.first.c_str(),d.second); puts(""); }
  for(S*x:A) printf("  state of %ld starts, first: position %ld parity %ld flag %ld, bytes left out %d, odd %d, pc %04X, dots past the line start %lld, cycle parity %d\n",x->who,x->first/4,x->first/2%2,x->first%2,x->sh,x->n.odd,x->n.pc,(long long)(3*x->n.cyc-x->n.fs)-240*341,(int)((x->n.cyc^x->par)&1)); }
