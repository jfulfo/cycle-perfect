// the complete state as named bytes, times relative to now
#include <vector>
#include <string>
struct FS { std::vector<u8> b; std::vector<std::string> nm; };
static void flat(const Nes&n,FS&o){ o.b.clear(); o.nm.clear(); auto put=[&](const char*s,const void*p,size_t k){ const u8*q=(const u8*)p; for(size_t i=0;i<k;i++){ char t[40]; sprintf(t,"%s+%03zX",s,i); o.b.push_back(q[i]); o.nm.push_back(t); } };
#define PF(f) put(#f,&n.f,sizeof n.f)
  PF(ram);PF(vram);PF(pal);PF(oam);PF(ctrl);PF(mask);PF(vbl);PF(oamaddr);PF(fx);PF(w);PF(rbuf);PF(ppudb);PF(v);PF(t);PF(odd);PF(mctl);PF(mchr0);PF(mchr1);PF(mprg);PF(msh);PF(mcnt);PF(strobe);PF(sh1);PF(sh2);PF(pad);PF(apu);PF(dmc_on);PF(dmc_left);PF(a);PF(x);PF(y);PF(s);PF(p);PF(pc);PF(evk);
  long long rel=(long long)(n.fs-3*n.cyc); put("dot",&rel,8); u8 par=n.cyc&1; put("parity",&par,1); u8 np=n.nmi_at!=NEVER; put("nmi pending",&np,1); }
