// Independent replay of the finished movie. It knows nothing of the planner or the model: it plays the inputs from power-on,
// checks the machine at every frame and compares the COMPLETE state at the two ends of the loop.
// usage: verify ROM in.bin A END [align fill brq [trace every [par vbl [block]]]]   (vbl=1: blank flag up at power-on, the first input byte is left out)
// block: also print, for each block of so many frames, a sum over its frames of a hash of the game position
#include "nes.hpp"
#include <vector>
static void flat(const Nes&n,std::vector<unsigned char>&o){ // everything that can influence the future, with times relative to now
  auto put=[&](const void*p,size_t k){ const unsigned char*q=(const unsigned char*)p; o.insert(o.end(),q,q+k); };
  put(n.ram,2048);put(n.vram,2048);put(n.pal,32);put(n.oam,256);put(&n.ctrl,1);put(&n.mask,1);put(&n.vbl,1);put(&n.oamaddr,1);put(&n.fx,1);put(&n.w,1);put(&n.rbuf,1);put(&n.ppudb,1);put(&n.v,2);put(&n.t,2);put(&n.odd,1);
  put(&n.mctl,1);put(&n.mchr0,1);put(&n.mchr1,1);put(&n.mprg,1);put(&n.msh,1);put(&n.mcnt,1);put(&n.strobe,1);put(&n.sh1,1);put(&n.sh2,1);put(&n.pad,1);put(n.apu,0x18);put(&n.dmc_on,1);put(&n.dmc_left,2);
  put(&n.a,1);put(&n.x,1);put(&n.y,1);put(&n.s,1);put(&n.p,1);put(&n.pc,2);put(&n.evk,1); long long rel=(long long)(n.fs-3*n.cyc); put(&rel,8); unsigned char par=(n.cyc^Nes::parx)&1; put(&par,1); long long nm=n.nmi_at==NEVER?-1:(long long)(n.nmi_at-n.cyc); put(&nm,8); unsigned char recent=(n.cyc-n.mlast)<3; put(&recent,1); }
int main(int c,char**v){ if(c<5||!load_rom(v[1])) return 1; FILE*f=fopen(v[2],"rb"); long A=atol(v[3]),E=atol(v[4]); int al=c>5?atoi(v[5]):0,fill=c>6?atoi(v[6]):0; Nes::brq=c>7?atoi(v[7]):0; long every=c>8?atol(v[8]):0;
  Nes::parx=c>9?atoi(v[9]):0; int vb=c>10?atoi(v[10]):0; long blk=c>11?atol(v[11]):0; unsigned long long ps=0; static Nes n; n.power(fill,al); n.vbl=vb; std::vector<unsigned char> sa,se; long k=vb,lag=0; if(vb) fgetc(f); unsigned u=0; int b; bool lr=false; long badv=0; unsigned long long cA=0; long lines=0,pieces=0; int pl=-1,pp=-1; long hist[256]={0}; int minlv=0;(void)minlv;
  for(;k<E&&(b=fgetc(f))!=EOF;){ if((b&3)==3||(b&12)==12) lr=true; n.frame_run(b); k++; u|=n.viol; if(n.viol&~(unsigned)V_LATEOAM){ printf("bad event %X at frame %ld, pc %04X\n",n.viol,k,n.viol_pc); badv++; break; } n.viol=0;
    if(k>A){ int l=n.ram[0x70]>>4,p=n.ram[0x1A]; int lo=(n.ram[0x70]>>4)*10+(n.ram[0x70]&15); (void)l; if(pl>=0) lines+=(lo-pl+100)%100; pl=lo; if(pp>=0) pieces+=(p-pp)&255; pp=p; hist[n.ram[0x64]]++; }
    if(k==A){ flat(n,sa); cA=n.cyc; pl=(n.ram[0x70]>>4)*10+(n.ram[0x70]&15); pp=n.ram[0x1A]; }
    if(blk){ unsigned long long h=1469598103934665603ull^k; for(int i=0x400;i<0x4C8;i++) h=(h^n.ram[i])*1099511628211ull; for(int i:{0x17,0x18,0x1A,0x60,0x61,0x62,0x64,0x70,0x71,0xBF,0xC0}) h=(h^n.ram[i])*1099511628211ull; ps+=h^(h>>29); if(k%blk==0||k==E){ printf("P %ld %016llX\n",k,ps); ps=0; } }
    if(every&&k%every==0){ unsigned h=0; for(int i=0;i<2048;i++) h=h*31+n.ram[i]; printf("T %ld cycle %llu ram %08X\n",k,n.cyc,h); } }
  flat(n,se); int d=0; for(size_t i=0;i<sa.size();i++) if(sa[i]!=se[i]){ if(d++<40) printf("state byte %zu: %02X / %02X\n",i,sa[i],se[i]); } int lv=0; for(int i=0;i<256;i++) lv+=hist[i]>0;
  printf("align %d fill %02X branch rule %d parity %d flag %d: frames %ld (loop %ld), cycles in the loop %llu, lines %ld, pieces %ld, levels seen %d, frames whose work overran the interrupt %u, sample fetches %u, opposite directions pressed: %s, events %X\n",al,fill,Nes::brq,Nes::parx,vb,k,k-A,n.cyc-cA,lines,pieces,lv,n.lag_n,n.dmcs,lr?"YES":"no",u);
  printf("state at %ld and %ld: %zu bytes, %d different -> %s\n",A,E,sa.size(),d,(d||badv)?"NOT CLOSED":"IDENTICAL"); return d||badv; }
