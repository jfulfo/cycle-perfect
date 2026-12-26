// the fast model (../pm.h), stepped instruction by instruction for the comparison; the tunnel byte is BF, never 1B, on both sides
#include "../pm.h"
static int tunnel(void*m){ return 0xBF; }
static M m; static long base;
void f_init(const char*dir,int dsw){ rom_load(dir); pm_reset(&m,dsw); base=0; }
void f_in(int a,int b){ pm_in(&m,a,b); }
int f_wrap(void){ if(m.cyc<FRAME_END) return 0; m.cyc-=FRAME_CYC; base+=FRAME_CYC; m.frame++; if(m.irq_mask) m.irq_pend=1; return 1; }
int f_step(void){ if(m.irq_pend&&m.z.iff1&&!m.z.ei){ m.irq_pend=0; m.cyc+=z80_im2(&m); return 1; } m.cyc+=z80_step(&m); return 0; }
long f_time(void){ return base+m.cyc; } unsigned char*f_mem(void){ return m.mem; } unsigned char*f_rom(void){ return ROM; }
void f_regs(unsigned short*o){ Z80*z=&m.z; o[0]=z->pc.w;o[1]=z->sp.w;o[2]=z->af.w;o[3]=z->bc.w;o[4]=z->de.w;o[5]=z->hl.w;o[6]=z->ix.w;o[7]=z->iy.w; }
void f_setcyc(int c){ m.cyc=c; } int f_cyc(void){ return m.cyc; } int f_mask(void){ return m.irq_mask; } int f_vec(void){ return m.vec; } int f_pend(void){ return m.irq_pend; }
void f_run(void){ pm_frame(&m); base+=FRAME_CYC; } void f_z(unsigned char*o){ Z80*z=&m.z; o[0]=z->i;o[1]=z->r;o[2]=z->iff1;o[3]=z->iff2;o[4]=z->im;o[5]=z->halt;o[6]=z->ei; } void f_regs2(unsigned short*o){ Z80*z=&m.z; o[0]=z->af2.w;o[1]=z->bc2.w;o[2]=z->de2.w;o[3]=z->hl2.w; }
