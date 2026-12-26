// Contra: fast version of frame() of common.hpp. Include after common.hpp and nesfast.hpp; call fast_init() once after loadlegal().
static u8 CMARK[0x80000];
static void fast_init(){ for(u32 o=0;o<0x20000;o++) CMARK[o]=LEGAL[o]?0:1; for(u32 a_=0xC0AD;a_<=0xC0B5;a_++) CMARK[PRGN-0x4000+(a_&0x3FFF)]=1; nf::mark=CMARK; nf::flush(); }
struct HC{ static constexpr bool IGN=false,BND=true,PRE=true;
  bool before(Nes&n){ u16 pc=n.pc; if(pc==0xC0AD) endcyc=n.cyc; if(n.nmi_at>n.cyc-1){ u32 o=n.romoff(pc); if(!LEGAL[o]&&!offl){ offl=1; offpc=pc; offfrom=n.lastpc; offbank=o>>14; offS=n.s; } } return false; }
  bool after(Nes&n){ if(nf::stepnmi&&nf::steppc>=0xC0AF&&nf::steppc<=0xC0B5){ nested=1; nestS=n.s; nestpc=nf::steppc; } return offl!=0; } };
static void frame_fast(Nes&n,const Ev&e){ if(e.k&1) n.ram[0x30]=e.l; if(e.k&2) n.ram[0x32]=n.ram[0x33]=9; if(e.k&4){ n.ram[0xaa]=e.w; n.ram[0xab]=e.w; }
  n.pad=e.a; n.pad2=e.b; n.boundary=0; n.polled=0; nested=0; endcyc=-1; offl=0; if(!(n.trip&~T_MISALIGN)){ HC h; nf::run_hook(n,n.cyc+200000,h); }
  if(n.boundary&&n.nmi_at!=NEVER) for(int i=0;i<4&&n.nmi_at!=NEVER;i++) step1(n);
  if(!n.polled) n.lag++; }
