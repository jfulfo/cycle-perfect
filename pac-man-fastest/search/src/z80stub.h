#include <stdlib.h>
// Pac-Man (Midway/Namco) main board, own implementation, for the Z80 core in z80core.inc.
// Memory map and clocks from MAME's description of the board; no code copied.
#ifndef PM_H
#define PM_H
#include <stdio.h>
#include <stdlib.h>
#include "z80.h"
#define FRAME_CYC 50688            // 384*264 pixels at 6.144 MHz, CPU at 3.072 MHz
#define FRAME_END (FRAME_CYC-1)    // MAME 0.289 already accepts the interrupt at an instruction boundary one cycle before the frame time (measured)
typedef struct {
  Z80 z;
  u8 mem[0x1000];                    // 4000-4FFF: video 000-3FF, colour 400-7FF, (800-BFF unmapped), RAM C00-FFF
  u8 in0,in1,dsw;                  // active low inputs as read at 5000, 5040, 5080
  u8 irq_mask, irq_pend, vec, flip;
  int32_t cyc; u32 frame; u32 lag; // lag: vblanks with the interrupt masked or still pending
} M;
static u8 ROM[0x4000];
static u32 pm_badrd, pm_badwr;
#define MB(m,a) ((m)->mem[(a)-0x4000])
#ifndef RDHOOK
#define RDHOOK(m,a)
#endif
#ifndef WRHOOK
#define WRHOOK(m,a,v)
#endif
static inline u8 RD(M*m,u16 a){ RDHOOK(m,a); a&=0x7fff; if(a<0x4000) return ROM[a]; a&=0x5fff;
  if(a<0x4800) return m->mem[a-0x4000]; if(a<0x4C00){ pm_badrd++; return 0xBF; } if(a<0x5000) return m->mem[a-0x4000];
  switch(a&0xC0){ case 0: return m->in0; case 0x40: return m->in1; case 0x80: return m->dsw; default: return 0; } }
static inline void WR(M*m,u16 a,u8 v){ WRHOOK(m,a,v); a&=0x7fff; if(a<0x4000){ pm_badwr++; return; } a&=0x5fff;
  if(a<0x4800||(a>=0x4C00&&a<0x5000)){ m->mem[a-0x4000]=v; return; } if(a<0x5000){ pm_badwr++; return; }
  if((a&0xC0)==0){ if((a&7)==0){ m->irq_mask=v&1; if(!(v&1)) m->irq_pend=0; } else if((a&7)==3) m->flip=v&1; } }
static inline u8 IN(M*m,u16 a){return 0xff;}
static inline void OUT(M*m,u16 a,u8 v){ m->vec=v; }
static inline int z80_step(M*m){return 0;} static void z80_tables(){} static inline void push(M*m,Z80*z,u16 v){} static inline u16 rd16(M*m,u16 a){return 0;}
static int z80_im2(M*m){ Z80*z=&m->z; if(z->halt){z->halt=0;z->pc.w++;} z->iff1=z->iff2=0; z->r=(z->r&0x80)|((z->r+1)&0x7f); push(m,z,z->pc.w);
  u16 v=(z->i<<8)|m->vec; z->pc.w=rd16(m,v); z->wz.w=z->pc.w; z->q=0; return 19; }
static void rom_load(void){ const char*d=getenv("PMROM"); char p[512]; static const char*n[4]={"pacman.6e","pacman.6f","pacman.6h","pacman.6j"};
  for(int i=0;i<4;i++){ snprintf(p,sizeof p,"%s/%s",d?d:".",n[i]); FILE*f=fopen(p,"rb"); if(!f||fread(ROM+i*0x1000,1,0x1000,f)!=0x1000){ fprintf(stderr,"cannot read %s\n",p); exit(2);} fclose(f);} z80_tables(); }
static void pm_reset(M*m,u8 dsw){ if(getenv("DIP")) dsw=strtol(getenv("DIP"),0,16); memset(m,0,sizeof *m); m->dsw=dsw; m->in0=m->in1=0xff; m->z.sp.w=0xffff; m->z.af.w=0xffff; m->z.ix.w=m->z.iy.w=0xffff; }
static int pm_noskip;
// Run to the next vblank. The idle loop at 238D (37 cycles, no pending task) is fast-forwarded; checked by selftest.
static void pm_frame(M*m){
  while(m->cyc<FRAME_END){
    if(m->irq_pend&&m->z.iff1&&!m->z.ei){ m->irq_pend=0; m->cyc+=z80_im2(m); }
    if(m->z.pc.w==0x238D&&!pm_noskip&&!m->irq_pend){ u16 p=MB(m,0x4C82)|MB(m,0x4C83)<<8;
      if(p>=0x4CC0&&p<0x4D00&&(MB(m,p)&0x80)){ int k=(FRAME_END-1-m->cyc)/37; if(k>0){ m->cyc+=k*37; m->z.hl.w=p; } } }
    m->cyc+=z80_step(m);
  }
  m->cyc-=FRAME_CYC; m->frame++;
  if(m->irq_mask){ if(m->irq_pend) m->lag++; m->irq_pend=1; } else m->lag++;
}
// input bits (pressed = 1 here; inverted into the active-low ports)
enum { J_U=1,J_L=2,J_R=4,J_D=8, RACK=0x10, COIN1=0x20, COIN2=0x40, SVC1=0x80 };       // port 0
enum { P2_U=1,P2_L=2,P2_R=4,P2_D=8, SVCMODE=0x10, START1=0x20, START2=0x40, COCKTAIL=0x80 }; // port 1
static inline void pm_in(M*m,u8 a,u8 b){ m->in0=~a; m->in1=~b; }
static inline void pm_step(M*m,u8 a,u8 b){ pm_in(m,a,b); pm_frame(m); }
static inline int bcd(u8 v){ return (v>>4)*10+(v&15); }
static inline int pm_score(M*m,int pl){ u8*s=&MB(m,0x4E80+4*pl); return bcd(s[0])+100*bcd(s[1])+10000*bcd(s[2]); }
#define DSW_DEF 0xC9   // 1 coin 1 credit, 3 lives, bonus 10000, normal difficulty, normal names
#endif
