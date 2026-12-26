// Do runs from different power-on states reach the same COMPLETE state? usage: merge ROM in.bin FRAMES
// Every start is run next to a reference start; after each frame the complete state is compared.
#define FACTS
#include "nes.hpp"
#include <vector>
#include <string>
struct S{ u8 b[35+2048+2048+32+256]; };
static const char*nm[]={"a","x","y","s","p","early","par","odd","vbl","nmi","ctrl","mask","oamaddr","w","fineX","mctl","mchr0","mchr1","mprg","msh","mcnt","strobe","sh1","sh2","pad","pc","pc","t","t","v","v","pos","pos","pos","pos"};
static void st(const Nes&n,S&r,int parx){ u8 age=n.nmi_at==NEVER?0:n.cyc-n.nmi_at>3?3:n.cyc-n.nmi_at; u32 pos=(u32)(3*n.cyc+1-n.fs);
  u8 h[]={n.a,n.x,n.y,n.s,n.p,n.early,(u8)((n.cyc^parx)&1),n.odd,n.vbl,age,n.ctrl,n.mask,n.oamaddr,n.w,n.fx,n.mctl,n.mchr0,n.mchr1,n.mprg,n.msh,n.mcnt,n.strobe,n.sh1,n.sh2,n.pad,(u8)n.pc,(u8)(n.pc>>8),(u8)n.t,(u8)(n.t>>8),0,0,(u8)pos,(u8)(pos>>8),(u8)(pos>>16),(u8)(pos>>24)};
  memcpy(r.b,h,35); memcpy(r.b+35,n.ram,2048); memcpy(r.b+35+2048,n.vram,2048); memcpy(r.b+35+4096,n.pal,32); memcpy(r.b+35+4128,n.oam,256); }
static std::string name(int i){ char t[40]; if(i<35) return nm[i]; if(i<35+2048) sprintf(t,"ram%03X",i-35); else if(i<35+4096) sprintf(t,"vram%03X",i-35-2048); else if(i<35+4128) sprintf(t,"pal%02X",i-35-4096); else sprintf(t,"oam%02X",i-35-4128); return t; }
static void rnd(u8*p,int k,u32 s){ for(int i=0;i<k;i++){ s=s*1664525u+1013904223u; p[i]=s>>24; } }
struct V{ const char*t; int fill,al,par,vbl,q,mem; };
static void start(Nes&n,const V&v){ n.power(v.fill<0?0:v.fill,v.al); if(v.fill<0) rnd(n.ram,2048,-v.fill); n.vbl=v.vbl; if(v.mem){ rnd(n.vram,2048,5); rnd(n.pal,32,6); for(int i=0;i<32;i++) n.pal[i]&=63; rnd(n.oam,256,7); n.mctl=0x1F; n.mchr0=9; n.mchr1=22; n.banks(); } }
static void frame(Nes&n,const V&v,u8 b){ Nes::brq=v.q; Nes::parx=v.par; n.pad=b; n.boundary=0; while(!n.boundary){ n.one(); if(!n.boundary) n.skipidle(); } }
int main(int c,char**w){ load_rom(w[1]); FILE*f=fopen(w[2],"rb"); long N=atol(w[3]); std::vector<u8> in(N); if(fread(in.data(),1,N,f)!=(size_t)N) return 1; static Nes a,b; static S x,y;
  V R={"reference",0,0,0,0,0,0}; V T[]={{"RAM FF",255,0,0,0,0,0},{"RAM random 1",-1234,0,0,0,0,0},{"RAM random 2",-99,0,0,0,0,0},{"video, palette, sprites, mapper random",0,0,0,0,0,1},{"everything random",-77,0,0,0,0,1},{"rule 1",0,0,0,0,1,0},{"parity 1",0,0,1,0,0,0},{"1 dot earlier/later (-1)",0,-1,0,0,0,0},{"1 dot (+1)",0,1,0,0,0,0},{"flag up, short movie",0,0,0,1,0,0},{"flag up, short movie, parity 1",0,0,1,1,0,0},{"flag up, short movie, -1",0,-1,0,1,0,0},{"flag up, short movie, +1",0,1,0,1,0,0}};
  for(V&v:T){ start(a,R); start(b,v); long last=-1,same=0,lastf=-1; u64 q13=FC_[13],q14=FC_[14]; std::vector<long> cnt(sizeof(S)); if(v.vbl) frame(a,R,in[0]); 
    for(long i=v.vbl;i<N;i++){ frame(a,R,in[i]); frame(b,v,in[i]); st(a,x,0); st(b,y,v.par); if(memcmp(&x,&y,sizeof(S))){ last=i; for(size_t j=0;j<sizeof(S);j++) if(x.b[j]!=y.b[j]&&!(j>=35+0x755&&j<35+4128)&&j>=0){ lastf=i; break; } if(i>=N-100000) for(size_t j=0;j<sizeof(S);j++) if(x.b[j]!=y.b[j]) cnt[j]++; } else same++; }
    printf("%s: ",v.t); printf("[apart from ram 755-7FF and video memory/palette: equal from frame %ld on; accesses to ram 755-7FF by both: %lu reads %lu writes] ",lastf+1,FC_[13]-q13,FC_[14]-q14); if(last<N-1) printf("same complete state from frame %ld on",last+1); else { printf("not the same at the end; equal in %ld frames; bytes that differ at the end:",same); int k=0; for(size_t j=0;j<sizeof(S);j++) if(x.b[j]!=y.b[j]&&k++<40) printf(" %s(%d/%d)",name(j).c_str(),x.b[j],y.b[j]); printf(" [%d]; bytes that ever differ in the last 100000 frames:",k); k=0; for(size_t j=0;j<sizeof(S);j++) if(cnt[j]&&k++<40) printf(" %s:%ld",name(j).c_str(),cnt[j]); printf(" [%d]",k); } printf("\n"); fflush(stdout); } }
