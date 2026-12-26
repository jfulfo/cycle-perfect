// Lockstep comparison of model.h with the real ROM code: random and guided inputs on 22-6, fires disabled,
// hammers deactivated. Timer death suppressed by holding the frame timer so that long walks are tested.
#include "dk.h"
#include "mk226.h"
#include "model.h"
static M base,m;
static u64 rs=88172645463325252ull; static u32 rn(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs>>11; }
#define G(a) RAMB(&m,a)
static S get(void){ S s; memset(&s,0,sizeof s); s.x=G(0x6203);s.xf=G(0x6204);s.y=G(0x6205);s.yf=G(0x6206);s.dxh=G(0x6210);s.dxl=G(0x6211);s.vh=G(0x6212);s.vl=G(0x6213);s.t=G(0x6214);s.jmp=G(0x6216);s.land=G(0x621E);s.apex=G(0x621F);s.far=G(0x6220);s.onl=G(0x6215);s.tog=G(0x6222);s.mv=G(0x620F);s.lt=G(0x621B);s.lb=G(0x621C);s.y0=G(0x620E);s.ind=G(0x6291);for(int i=0;i<8;i++) if(G(0x6292+i)) s.mask|=1<<i; s.alive=G(0x6200); return s; }
int main(int c,char**v){ rom_load(); mk_start(&base,22,5,0,0,0x80); long runs=c>1?atol(v[1]):2000, steps=0; if(c>2) rs^=strtoull(v[2],0,0)*0x9E3779B97F4A7C15ull;
  for(int r=2;r<32;r++) for(int k=0;k<32;k++) TILE0[r][k]=base.vid[(31-k)*32+r];
  long deaths=0,falls=0,riv=0,clears=0,maskmin=8; static u8 seen[256][256]; 
  for(long n=0;n<runs;n++){ m=base; S s=get(); if(n==0){ S t=START; canon(&s); if(memcmp(&s,&t,sizeof s)){ puts("START mismatch"); return 1; } }
    int in=0,hold=0; int style=rn()%4; int prevj=0;
    if(n%2){ // teleport to a random place on a random floor with a random rivet mask
      static const u8 FY_[5]={0xF0,0xC8,0xA0,0x78,0x50}; int f=rn()%5; G(0x6205)=FY_[f]; G(0x6203)=0x16+rn()%0xD5; u8 mk=rn(); int cnt=0;
      for(int i=0;i<8;i++){ int b=(mk>>i)&1; G(0x6292+i)=b; cnt+=b; if(!b){ int off=(i&1?0x12B:0x2CB)+5*(i>>1); base.vid[0]=base.vid[0]; m.vid[off]=m.vid[off-1]=m.vid[off+1]=0x10; } } G(0x6290)=cnt; if(!cnt) continue; }
    for(int k=0;k<3000;k++){
      if(hold<=0){ static const u8 opt[12]={0,1,2,4,8,16,17,18,1,2,4,8}; in= style==3? rn()&31 : opt[rn()%12]; hold= (in&16)?1: 1+rn()%(style==0?4:style==1?20:70); } hold--;
      // disable fires / hammers / timers (enemy-free relaxation)
      G(0x63A0)=0; for(int i=0;i<5;i++) G(0x6400+32*i)=0; G(0x6680)=G(0x6690)=0; G(0x62B4)=200; G(0x6011)=0; 
      m.in0=in; S p=get(); int done; { S q=p; done=mstep(&q,in); s=q; }
      dk_frame(&m); steps++;
      if(done){ if(G(0x600A)!=0x16){ printf("clear mismatch run %ld step %d\n",n,k); return 1; } clears++; break; }
      S g=get(); int dead=!s.alive;
      if(G(0x600A)==0x16){ puts("unexpected clear"); return 1; }
      S a=g,b=s; if(dead){ if(g.alive||G(0x600A)!=0x0D){ printf("death mismatch run %ld step %d x%02x y%02x\n",n,k,p.x,p.y); return 1; } deaths++; break; }
      canon(&a); canon(&b); if(memcmp(&a,&b,sizeof a)){ printf("MISMATCH run %ld step %d in %d\n prev",n,k,in); for(int i=0;i<(int)sizeof p;i++) printf(" %02x",((u8*)&p)[i]); printf("\n rom "); for(int i=0;i<(int)sizeof p;i++) printf(" %02x",((u8*)&a)[i]); printf("\n mod "); for(int i=0;i<(int)sizeof p;i++) printf(" %02x",((u8*)&b)[i]); puts(""); return 1; }
      if(g.jmp&&!p.jmp&&!(in&16)) falls++; if(g.mask!=p.mask) riv++; seen[g.y][g.x]=1; if(__builtin_popcount(g.mask)<maskmin) maskmin=__builtin_popcount(g.mask);
    } }
  int cells=0; for(int y=0;y<256;y++) for(int x=0;x<256;x++) cells+=seen[y][x];
  printf("ok: %ld runs %ld frames, deaths %ld, walk-off falls %ld, rivets %ld, clears %ld, distinct (x,y) %d\n",runs,steps,deaths,falls,riv,clears,cells); }
