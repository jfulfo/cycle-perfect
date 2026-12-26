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
// unmapped reads 4800-4BFF float on the board. UNM = hex value, or r = a new random value each time (default BF as in MAME)
static int U_v=0xBF; static u64 U_r=88172645463325252ULL;
#ifndef UNMHOOK
#define UNMHOOK(m,a)
#endif
static u8 pm_lastvideo(void*m); static long U_n,U_1b;
static inline u8 pm_unmapped(void*m,u16 a){ UNMHOOK(m,a); U_n++;
#ifdef UNMANS
  { int q=UNMANS(m,a); if(q>=0) return q; }
#endif
  if(U_v>=0) return U_v; if(U_v==-2){ u8 v=pm_lastvideo(m); if(v==0x1B) U_1b++; return v; } U_r^=U_r<<13; U_r^=U_r>>7; U_r^=U_r<<17; return U_r>>20; }
#define MB(m,a) ((m)->mem[(a)-0x4000])
#ifndef RDHOOK
#define RDHOOK(m,a)
#endif
#ifndef WRHOOK
#define WRHOOK(m,a,v)
#endif
// WAIT STATES as documented from Midway's drawing of the sync bus controller: a CPU memory read with A14 = 1 whose T2 lies in a T-state of the video (2H high)
// takes one T-state more. Writes, ROM, I/O, refresh never wait. 2H changes every T-state; which parity is the video's, counted from the interrupt, is not known: PMWAIT = 0 or 1.
static int W_on, W_p; static int w_t, w_add; // w_t: T-state (absolute) at which the next RAM read of this instruction starts; w_add: waits so far
static long w_cnt[2]; static u32 w_ops[4][256];
static inline void w_read(u16 a){ if(W_on&&(a&0x4000)){ int w=((w_t+1)&1)==W_p; w_add+=w; w_t+=3+w; w_cnt[w]++; } }
static inline u8 RD(M*m,u16 a){ w_read(a); RDHOOK(m,a); a&=0x7fff; if(a<0x4000) return ROM[a]; a&=0x5fff;
  if(a<0x4800) return m->mem[a-0x4000]; if(a<0x4C00){ pm_badrd++; return pm_unmapped(m,a); } if(a<0x5000) return m->mem[a-0x4000];
  switch(a&0xC0){ case 0: return m->in0; case 0x40: return m->in1; case 0x80: return m->dsw; default: return 0; } }
// UNM = v: the bus keeps what the video read in the slot before (2H high). Address from the VRAM addresser sheet (M051-00932-B032), not flipped.
static u8 pm_lastvideo(void*q){ M*m=q; long i=(long)w_t-3+3; if(i<0) i+=50688; long p=2*(i%50688); int h=128+(48+p)%384, v=496+p/384; if(v>=512) v-=264; int a, b8=v>>3&31; // bits: 8V..128V
  if(!(h&256)){ int x=h>>4&7; if(x==0||x==7){ int s=(h>>6&1)*0xF; a=(h>>2&1)<<10|s<<6|(h>>3&1)<<5|b8; } else a=0xFF0|(h>>6&1)<<3|(h>>5&1)<<2|(h>>4&1)<<1|(h>>2&1); }
  else a=(h>>2&1)<<10|b8<<5|(h>>3&31); return m->mem[a]; }
static inline void WR(M*m,u16 a,u8 v){ WRHOOK(m,a,v); a&=0x7fff; if(a<0x4000){ pm_badwr++; return; } a&=0x5fff;
  if(a<0x4800||(a>=0x4C00&&a<0x5000)){ m->mem[a-0x4000]=v; return; } if(a<0x5000){ pm_badwr++; return; }
  if((a&0xC0)==0){ if((a&7)==0){ m->irq_mask=v&1; if(!(v&1)) m->irq_pend=0; } else if((a&7)==3) m->flip=v&1; } }
static inline u8 IN(M*m,u16 a){return 0xff;}
static inline void OUT(M*m,u16 a,u8 v){ m->vec=v; }
#define z80_step z80_step_raw
#include "z80core.inc"
#undef z80_step
// start of the first data read inside each instruction (T-states before it), from the machine cycles in the Z80 manual
static int w_first(u16 pc){ u8 o=ROM[pc&0x3fff],p=ROM[(pc+1)&0x3fff]; if(o==0xDD||o==0xFD){ if(p==0x2A) return 14; if(p==0xE1||p==0xE3) return 8; return 16; } if(o==0xCB) return 8; if(o==0xED) return (p&0xC7)==0x43?14:8; if(o==0x3A||o==0x2A) return 10; if((o&0xC7)==0xC0) return 5; return 4; }
static inline int z80_step(M*m){ if(!W_on) return z80_step_raw(m); u16 pc=m->z.pc.w; w_t=m->cyc+w_first(pc); w_add=0; int c=z80_step_raw(m);
#ifdef W_STAT
  if(w_t!=m->cyc+w_first(pc)){ u8 o=ROM[pc],q=ROM[(pc+1)&0x3fff]; if(o==0xCB) w_ops[1][q]++; else if(o==0xED) w_ops[2][q]++; else if(o==0xDD||o==0xFD) w_ops[3][q]++; else w_ops[0][o]++; }
#endif
  return c+w_add; }
// idle loop at 238D: LD HL,(4C82) / LD A,(HL) / AND A / JP M: 37 T plus 0-3 waits; runs whole iterations up to the limit
static inline int idle1(int t){ int e=t; if(!W_on) return 37; t+=10; for(int i=0;i<2;i++) t+=3+(((t+1)&1)==W_p); t+=4; t+=3+(((t+1)&1)==W_p); t+=14; return t-e; }
static inline void idle(M*m,int lim,u16 p){ int t=m->cyc,k=0; if(!W_on){ k=(lim-t)/37; if(k>0) t+=k*37; } else for(;;){ int d=idle1(t); if(t+d>lim) break; t+=d; k++; } if(k>0){ m->cyc=t; m->z.hl.w=p; } }
static int z80_im2(M*m){ Z80*z=&m->z; if(z->halt){z->halt=0;z->pc.w++;} z->iff1=z->iff2=0; z->r=(z->r&0x80)|((z->r+1)&0x7f); push(m,z,z->pc.w);
  u16 v=(z->i<<8)|m->vec; z->pc.w=rd16(m,v); z->wz.w=z->pc.w; z->q=0; return 19; }
static void rom_load(void){ if(getenv("UNM")) U_v=getenv("UNM")[0]=='r'?-1:getenv("UNM")[0]=='v'?-2:strtol(getenv("UNM"),0,16); const char*wq=getenv("PMWAIT"); W_on=wq&&(*wq=='0'||*wq=='1'); W_p=W_on?*wq-'0':0; fprintf(stderr,"wait states: %s\n",W_on?(W_p?"parity 1":"parity 0"):"off"); const char*d=getenv("PMROM"); char p[512]; static const char*n[4]={"pacman.6e","pacman.6f","pacman.6h","pacman.6j"};
  for(int i=0;i<4;i++){ snprintf(p,sizeof p,"%s/%s",d?d:".",n[i]); FILE*f=fopen(p,"rb"); if(!f||fread(ROM+i*0x1000,1,0x1000,f)!=0x1000){ fprintf(stderr,"cannot read %s\n",p); exit(2);} fclose(f);} z80_tables(); }
static void pm_reset(M*m,u8 dsw){ if(getenv("DIP")) dsw=strtol(getenv("DIP"),0,16); memset(m,0,sizeof *m); m->dsw=dsw; m->in0=m->in1=0xff; m->z.sp.w=0xffff; m->z.af.w=0xffff; m->z.ix.w=m->z.iy.w=0xffff; }
static int pm_noskip;
// Run to the next vblank. The idle loop at 238D (37 cycles, no pending task) is fast-forwarded; checked by selftest.
static void pm_frame(M*m){
  while(m->cyc<FRAME_END){
    if(m->irq_pend&&m->z.iff1&&!m->z.ei){ m->irq_pend=0; m->cyc+=z80_im2(m); }
    if(m->z.pc.w==0x238D&&!pm_noskip&&!m->irq_pend){ u16 p=MB(m,0x4C82)|MB(m,0x4C83)<<8;
      if(p>=0x4CC0&&p<0x4D00&&(MB(m,p)&0x80)){ idle(m,FRAME_END-1,p); } }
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
