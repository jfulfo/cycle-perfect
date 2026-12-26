// Separate replay of menu walks: from the other power-on position, the walk, then the movie from its picture 285 on; compared with the movie from its own power-on.
// usage: walkcheck ROM movie K... -- FILE...    FILE name: pDOT_PARITY_FLAG.bin
#include "nes.hpp"
#include <string>
#include <vector>
#include <string.h>
static std::vector<u8> rd(const char*fn){ std::vector<u8> r; FILE*f=fopen(fn,"rb"); if(!f) return r; u8 b[65536]; size_t k; while((k=fread(b,1,65536,f))>0){ r.insert(r.end(),b,b+k); if(r.size()>2000000) break; } fclose(f); return r; }
static void start(Nes&n,long dot,int vbl){ n.power(0,0); // the first instruction starts in cycle 90000 (an even number, so that the parity is that of `parx`), DOT dots after the start of line 0
  n.cyc+=90000; n.fs=3*n.cyc-dot; n.vbl=vbl; n.boundary=0; n.evk=dot<240*341?0:dot<241*341+1?1:dot<261*341+1?2:dot<261*341+339?3:0; if(dot>=261*341+339) n.fs+=341*262; n.set_ev(); }
static int differ(const Nes&a,int pa,const Nes&b,int pb,bool pr){ int d=0; auto one=[&](const char*s,const void*x,const void*y,size_t k){ for(size_t i=0;i<k;i++) if(((const u8*)x)[i]!=((const u8*)y)[i]){ if(pr&&d<12) printf(" %s[%zu]",s,i); d++; } };
#define F(f) one(#f,&a.f,&b.f,sizeof a.f)
  F(a);F(x);F(y);F(s);F(p);F(pc);F(ram);F(vram);F(pal);F(oam);F(ctrl);F(mask);F(vbl);F(oamaddr);F(fx);F(w);F(rbuf);F(ppudb);F(v);F(t);F(odd);F(mctl);F(mchr0);F(mchr1);F(mprg);F(msh);F(mcnt);F(bank0);F(bank1);F(strobe);F(sh1);F(sh2);F(pad);F(apu);F(dmc_on);F(dmc_left);F(evk);F(early);
  long long pa1=3*a.cyc-a.fs,pb1=3*b.cyc-b.fs,ea=a.ev-a.cyc,eb=b.ev-b.cyc; one("position",&pa1,&pb1,8); one("next event",&ea,&eb,8); int qa=(a.cyc^pa)&1,qb=(b.cyc^pb)&1; one("parity",&qa,&qb,4); long long na=a.nmi_at==NEVER?-1:(long long)(a.nmi_at-a.cyc),nb=b.nmi_at==NEVER?-1:(long long)(b.nmi_at-b.cyc); one("interrupt",&na,&nb,8); return d; }
int main(int c,char**v){ load_rom(v[1]); Nes::brq=0; std::vector<u8> m=rd(v[2]); std::vector<long> K; int i=3; for(;strcmp(v[i],"--");i++) K.push_back(atol(v[i])); static Nes r,n; std::vector<Nes> R; Nes::parx=0; r.power(0,0); long k=0; for(long t:K){ for(;k<t;k++) r.frame_run(m[k]); R.push_back(r); }
  int good=0,all=0; for(i++;i<c;i++){ const char*b=strrchr(v[i],'/'); b=b?b+1:v[i]; long dot; int par,vb; if(sscanf(b,"p%ld_%d_%d",&dot,&par,&vb)!=3) continue; std::vector<u8> w=rd(v[i]); bool legal=true; for(u8 x:w) if((x&3)==3||(x&12)==12) legal=false; Nes::parx=par; start(n,dot,vb); u32 ev=0; for(u8 x:w){ n.frame_run(x); ev|=n.viol; } printf("%s: %zu pictures, input %s",b,w.size(),legal?"legal":"NOT LEGAL"); long q=285; bool ok=legal; for(size_t j=0;j<K.size();j++){ for(;q<K[j];q++) n.frame_run(m[q]); ev|=n.viol; int d=differ(R[j],0,n,par,true); printf("; movie picture %ld: %d differences",K[j],d); ok&=d==0; } ok&=!(ev&~(u32)V_LATEOAM); printf("; bad events %X -> %s\n",ev&~(u32)V_LATEOAM,ok?"SAME":"NOT THE SAME"); all++; good+=ok; } printf("%d of %d the same\n",good,all); return good!=all; }
