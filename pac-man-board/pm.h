// The main board of Pac-Man as a fast program: processor, memory, inputs, the interrupt once per picture, and the waits at the shared memory.
// Written by us after Midway's drawing and MAME's description of the memory map; no code copied, and nothing of the game's program in it.
// This is a model, not MAME and not a real board. The model of the gates in gate/ is the slower one that it was compared with.
#ifndef PM_H
#define PM_H
#include <stdio.h>
#include <stdlib.h>
#include "z80.h"
#define FRAME_CYC 50688            // clocks in a picture: 384 x 264 pixels at 6.144 MHz, processor at 3.072 MHz
#define FRAME_END (FRAME_CYC-1)    // the interrupt is seen at an instruction that ends one clock before this
typedef struct {
  Z80 z;
  u8 mem[0x1000];                  // 4000-4FFF: picture 000-3FF, colours 400-7FF, (800-BFF: no memory there), work memory C00-FFF
  u8 in0,in1,dsw;                  // inputs and switches as the program reads them at 5000, 5040, 5080
  u8 irq_mask, irq_pend, vec, flip;
  int32_t cyc; u32 frame;
} M;
static u8 ROM[0x4000];
#define MB(m,a) ((m)->mem[(a)-0x4000])

// WAITS. The drawing of the bus controller says: a read of the shared memory (A14 = 1) whose second clock falls into the picture's half of the bus (2H high) takes
// one clock more. Writes, reads of the program, inputs and refresh never wait. 2H changes with every clock, so whether a read waits depends only on when it begins.
static int waits=1;                // 0: no waits, as in MAME 0.289
static int w_t, w_add;             // clock at which the next read of this instruction begins; waits in this instruction so far
static inline void w_read(u16 a){ if(waits&&(a&0x4000)){ int w=((w_t+1)&1)==0; w_add+=w; w_t+=3+w; } }

// THE TUNNEL BYTE. A ghost in the tunnel makes the program read at 4800-4BFF, where no memory answers. The user of this file says what comes back.
static int tunnel(void*m);
// the byte that the picture read last, one pixel earlier (addresses from the drawing of the video memory addresser)
static u8 lastvideo(void*q){ M*m=q; long i=(long)w_t; if(i<0) i+=FRAME_CYC; long p=2*(i%FRAME_CYC); int h=128+(48+p)%384, v=496+p/384; if(v>=512) v-=264; int a, b8=v>>3&31;
  if(!(h&256)){ int x=h>>4&7; if(x==0||x==7){ int s=(h>>6&1)*0xF; a=(h>>2&1)<<10|s<<6|(h>>3&1)<<5|b8; } else a=0xFF0|(h>>6&1)<<3|(h>>5&1)<<2|(h>>4&1)<<1|(h>>2&1); }
  else a=(h>>2&1)<<10|b8<<5|(h>>3&31); return m->mem[a]; }

static inline u8 RD(M*m,u16 a){ w_read(a); a&=0x7fff; if(a<0x4000) return ROM[a]; a&=0x5fff;
  if(a<0x4800) return m->mem[a-0x4000]; if(a<0x4C00) return tunnel(m); if(a<0x5000) return m->mem[a-0x4000];
  switch(a&0xC0){ case 0: return m->in0; case 0x40: return m->in1; case 0x80: return m->dsw; default: return 0; } }
static inline void WR(M*m,u16 a,u8 v){ a&=0x7fff; if(a<0x4000) return; a&=0x5fff;
  if(a<0x4800||(a>=0x4C00&&a<0x5000)){ m->mem[a-0x4000]=v; return; } if(a<0x5000) return;
  if((a&0xC0)==0){ if((a&7)==0){ m->irq_mask=v&1; if(!(v&1)) m->irq_pend=0; } else if((a&7)==3) m->flip=v&1; } }
static inline u8 IN(M*m,u16 a){ return 0xff; }
static inline void OUT(M*m,u16 a,u8 v){ m->vec=v; }
#define z80_step z80_step_raw
#include "z80core.inc"
#undef z80_step
// clocks from the start of an instruction to its first read of data, from the machine cycles in the Z80 manual
static int w_first(u16 pc){ u8 o=ROM[pc&0x3fff],p=ROM[(pc+1)&0x3fff]; if(o==0xDD||o==0xFD){ if(p==0x2A) return 14; if(p==0xE1||p==0xE3) return 8; return 16; }
  if(o==0xCB) return 8; if(o==0xED) return (p&0xC7)==0x43?14:8; if(o==0x3A||o==0x2A) return 10; if((o&0xC7)==0xC0) return 5; return 4; }
static inline int z80_step(M*m){ w_t=m->cyc+w_first(m->z.pc.w); w_add=0; int c=z80_step_raw(m); return c+w_add; }
static int z80_im2(M*m){ Z80*z=&m->z; if(z->halt){z->halt=0;z->pc.w++;} z->iff1=z->iff2=0; z->r=(z->r&0x80)|((z->r+1)&0x7f); push(m,z,z->pc.w);
  w_t=m->cyc+13; w_add=0; u16 v=(z->i<<8)|m->vec; z->pc.w=rd16(m,v); z->wz.w=z->pc.w; z->q=0; return 19+w_add; }

// DIR holds the four program files of MAME's set pacman
static void rom_load(const char*d){ char p[1024]; static const char*n[4]={"pacman.6e","pacman.6f","pacman.6h","pacman.6j"};
  for(int i=0;i<4;i++){ snprintf(p,sizeof p,"%s/%s",d,n[i]); FILE*f=fopen(p,"rb"); if(!f||fread(ROM+i*0x1000,1,0x1000,f)!=0x1000){ fprintf(stderr,"cannot read %s\n",p); exit(2); } fclose(f); } z80_tables(); }
static void pm_reset(M*m,u8 dsw){ memset(m,0,sizeof *m); m->dsw=dsw; m->in0=m->in1=0xff; m->z.sp.w=0xffff; m->z.af.w=0xffff; m->z.ix.w=m->z.iy.w=0xffff; }
// one picture, from one start of the vertical blank to the next
static void pm_frame(M*m){
  while(m->cyc<FRAME_END){
    if(m->irq_pend&&m->z.iff1&&!m->z.ei){ m->irq_pend=0; m->cyc+=z80_im2(m); }
    m->cyc+=z80_step(m); }
  m->cyc-=FRAME_CYC; m->frame++;
  if(m->irq_mask) m->irq_pend=1; }
// inputs: two bytes for each picture, a bit is 1 while the switch is closed
enum { J_U=1,J_L=2,J_R=4,J_D=8, COIN1=0x20 };   // first byte: joystick up, left, right, down; coin
enum { START1=0x20 };                           // second byte: start button for one player
static inline void pm_in(M*m,u8 a,u8 b){ m->in0=~a; m->in1=~b; }
static inline void pm_step(M*m,u8 a,u8 b){ pm_in(m,a,b); pm_frame(m); }
static inline int bcd(u8 v){ return (v>>4)*10+(v&15); }
static inline int pm_score(M*m){ u8*s=&MB(m,0x4E80); return bcd(s[0])+100*bcd(s[1])+10000*bcd(s[2]); }
#endif
