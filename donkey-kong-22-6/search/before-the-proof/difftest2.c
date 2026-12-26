// Full game (fires, hammers, real timer, random RNG seeds) against the enemy-free model:
// every non-paused play frame must move Jumpman exactly as the model does for the "effective" input
// (hammer active => jump/up/down ignored; jump needs a fresh press), paused frames must change nothing,
// and time death must happen exactly on the first play frame >= 1106 that ends with Jumpman not airborne.
// Also records which instructions write to the variables the proof depends on.
#include <stdint.h>
#include <stdio.h>
#include "dk.h"
#define G(a) RAMB(&m,a)
static M base,m;
#include "mk226.h"
#include "model.h"
static u64 rs=88172645463325252ull; static u32 rn(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs>>11; }
static S get(void){ S s; memset(&s,0,sizeof s); s.x=G(0x6203);s.xf=G(0x6204);s.y=G(0x6205);s.yf=G(0x6206);s.dxh=G(0x6210);s.dxl=G(0x6211);s.vh=G(0x6212);s.vl=G(0x6213);s.t=G(0x6214);s.jmp=G(0x6216);s.land=G(0x621E);s.apex=G(0x621F);s.far=G(0x6220);s.onl=G(0x6215);s.tog=G(0x6222);s.mv=G(0x620F);s.lt=G(0x621B);s.lb=G(0x621C);s.y0=G(0x620E);s.ind=G(0x6291);for(int i=0;i<8;i++) if(G(0x6292+i)) s.mask|=1<<i; s.alive=G(0x6200); return s; }
// write watch by single-stepping the frame ourselves
static u8 wp[4][65536]; static int watch_on; 
static int cls(u16 a){ if((a>=0x6200&&a<0x6227)) return 0; if(a>=0x6290&&a<0x629A) return 1; if((a>=0x62B0&&a<0x62B5)||a==0x6386||a==0x6387||a==0x6227||a==0x6229) return 2; return -1; }
static void frame(void){ if(!watch_on){ dk_frame(&m); return; }
  while(m.cyc<FRAME_CYC){ if(m.nmi_pend){ m.nmi_pend=0; m.cyc+=z80_nmi(&m); } u16 pc=m.z.pc.w; 
    u8 a[0x27+10+7]; int k=0; for(int i=0x6200;i<0x6227;i++) a[k++]=G(i); for(int i=0x6290;i<0x629A;i++) a[k++]=G(i); for(int i=0x62B0;i<0x62B5;i++) a[k++]=G(i); a[k++]=G(0x6386); a[k++]=G(0x6387);
    m.cyc+=z80_step(&m); k=0; for(int i=0x6200;i<0x6227;i++) if(a[k++]!=G(i)) wp[0][pc]=1; for(int i=0x6290;i<0x629A;i++) if(a[k++]!=G(i)) wp[1][pc]=1; for(int i=0x62B0;i<0x62B5;i++) if(a[k++]!=G(i)) wp[2][pc]=1; if(a[k++]!=G(0x6386)) wp[2][pc]=1; if(a[k++]!=G(0x6387)) wp[2][pc]=1; }
  m.cyc-=FRAME_CYC; m.frame++; if(m.nmi_mask) m.nmi_pend=1; else m.lag++; }
int main(int c,char**v){ rom_load(); long runs=c>1?atol(v[1]):2000; if(c>2) rs^=strtoull(v[2],0,0)*0x9E3779B97F4A7C15ull; watch_on=c>3?atoi(v[3]):0;
  long nf=0,npause=0,nenemy=0,ntime=0,nham=0,nsq=0,late=0,smash=0; int maxlate=0; long clears=0,hbyrow=0;
  for(long n=0;n<runs;n++){ if(n%50==0){ mk_start(&base,22,5,rn()%300,rn()|1,0x80); if(n==0) for(int r=2;r<32;r++) for(int k=0;k<32;k++) TILE0[r][k]=base.vid[(31-k)*32+r]; }
    m=base; G(0x6018)=rn(); G(0x6019)=rn(); G(0x601A)=rn(); int mode=rn()%4; int style=rn()%4;
    if(mode){ static const u8 FY_[5]={0xF0,0xC8,0xA0,0x78,0x50}; int f=rn()%5; int x=0x16+rn()%0xD5; if(mode==2){ f=2; x=0x20+rn()%16; } if(mode==3){ f=3; x=0x70+rn()%24; } G(0x6205)=FY_[f]; G(0x6203)=x;
      if(rn()%2){ u8 mk=rn()|1; for(int i=0;i<8;i++){ int b=(mk>>i)&1; G(0x6292+i)=b; if(!b){ G(0x6290)--; int off=(i&1?0x12B:0x2CB)+5*(i>>1); m.vid[off]=m.vid[off-1]=m.vid[off+1]=0x10; } } } }
    // optional time skip so that the end of the timer is seen often
    int fr=0; if(rn()%2){ int k=1+rn()%3; fr=212*k; G(0x62B1)-=k; }
    int in=0,hold=0;
    for(;;){ if(hold<=0){ static const u8 opt[12]={0,1,2,4,8,16,17,18,1,2,4,8}; in= style==3? rn()&31 : opt[rn()%12]; if((mode>=2)&&rn()%3==0) in=16|(rn()%3); hold= (in&16)?1: 1+rn()%(style==0?4:style==1?20:70); } hold--;
      m.in0=in; if(rn()%64==0) m.in2^=0x80; if(rn()%64==0) m.in2^=(rn()&12); S p=get(); int pause=G(0x6350)!=0, ham=G(0x6217)==1; u8 prev=G(0x6011); u8 t4=G(0x62B4),t1=G(0x62B1),t6=G(0x6386),t7=G(0x6387); u8 fa=G(0x601A);
      int e=in; if((prev&16)) e&=~16; if(ham) e&=3;
      frame(); nf++; if((u8)(fa-1)!=G(0x601A)){ printf("missed interrupt\n"); return 1; }
      S g=get(); if(pause){ npause++; if(memcmp(&g,&p,sizeof g)||t4!=G(0x62B4)||t1!=G(0x62B1)||t6!=G(0x6386)||t7!=G(0x6387)){ puts("pause changed state"); return 1; } continue; }
      fr++; if(ham) nham++; if(G(0x6350)) smash++;
      S s=p; int done=mstep(&s,e);
      if(done){ if(G(0x600A)!=0x16){ puts("clear mismatch"); return 1; } clears++; break; } if(G(0x600A)==0x16){ puts("unexpected clear"); return 1; }
      int romdead=G(0x600A)==0x0D;
      if(!s.alive){ if(!romdead){ puts("model dead, rom alive"); return 1; } nsq++; break; }
      S a=g,b=s; if(romdead&&!g.alive) a.alive=1; canon(&a); canon(&b);
      if(memcmp(&a,&b,sizeof a)){ printf("MISMATCH run %ld fr %d in %d ham %d\n p",n,fr,in,ham); for(int i=0;i<(int)sizeof p;i++) printf(" %02x",((u8*)&p)[i]); printf("\n r"); for(int i=0;i<(int)sizeof p;i++) printf(" %02x",((u8*)&a)[i]); printf("\n m"); for(int i=0;i<(int)sizeof p;i++) printf(" %02x",((u8*)&b)[i]); puts(""); return 1; }
      int timedead= fr>=1106&&!s.jmp;
      if(g.alive&&romdead!=timedead){ printf("time death mismatch fr %d dead %d\n",fr,romdead); return 1; }
      if(romdead){ if(!g.alive&&!timedead) nenemy++; else { ntime++; if(fr>1106) late++; if(fr>maxlate) maxlate=fr; } break; } } }
  printf("ok: %ld runs %ld frames; paused %ld, hammer frames %ld, smashes %ld; deaths: enemy %ld, fall/square %ld, time %ld (after 1106 while airborne: %ld, latest %d); clears %ld; lag frames %u\n",runs,nf,npause,nham,smash,nenemy,nsq,ntime,late,maxlate,clears,m.lag);
  if(watch_on){ static const char*nm[3]={"Jumpman 6200-6226","rivets 6290-6299","timers 62B0-62B4,6386,6387"}; for(int k=0;k<3;k++){ printf("writers of %s:",nm[k]); for(int p=0;p<65536;p++) if(wp[k][p]) printf(" %04X",p); puts(""); } } }
