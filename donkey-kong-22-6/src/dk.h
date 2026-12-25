// Donkey Kong (TKG-04) main board, own implementation.
// Hardware description (memory map, clocks, DMA hookup, NMI mask) taken from reading MAME's
// dkong.cpp/dkong.h/i8257.cpp (BSD-3-Clause / see upstream); no code copied.
#ifndef DK_H
#define DK_H
#include <stdio.h>
#include <stdlib.h>
#include "z80.h"
#define FRAME_CYC 50688            // 384*264 pixels at 6.144 MHz, CPU at 3.072 MHz
typedef struct {
  Z80 z;
  u8 ram[0xC00];                   // 6000-6BFF
  u8 vid[0x400];                   // 7400-77FF
  u8 spr[0x400];                   // 7000-73FF (write only for the CPU in practice)
  u8 in0,in1,in2,dsw;
  u8 nmi_mask, nmi_pend, flip, palA, palB;
  u16 dma_addr[4], dma_cnt[4]; u8 dma_mode, dma_msb, drq;
  int32_t cyc;                     // cycles since the last vblank start
  u32 frame;                       // vblanks seen
  u32 lag;                         // vblanks with the NMI masked
} M;
static u8 ROM[0x5000];
static u32 dk_badread;
#define RAMB(m,a) ((m)->ram[(a)-0x6000])
static u8 io_rd(M*m,u16 a){
  if(a>=0x7000&&a<0x7400) return m->spr[a-0x7000];
  if(a==0x7C00) return m->in0; if(a==0x7C80) return m->in1; if(a==0x7D00) return m->in2; if(a==0x7D80) return m->dsw;
  dk_badread++; return 0; }
static void dma_run(M*m){ // ch0 -> latch -> ch1, both armed
  u16 s=m->dma_addr[0], d=m->dma_addr[1]; int n=(m->dma_cnt[0]&0x3fff)+1;
  for(int i=0;i<n;i++){ u16 a=s+i,b=d+i; u8 v= (a>=0x6000&&a<0x6C00)?m->ram[a-0x6000]:0; if(b>=0x7000&&b<0x7400) m->spr[b-0x7000]=v; else if(b>=0x6000&&b<0x6C00) m->ram[b-0x6000]=v; }
  m->cyc+=n*8+4; }
static void io_wr(M*m,u16 a,u8 v){
  if(a>=0x7000&&a<0x7400){ m->spr[a-0x7000]=v; return; }
  if(a>=0x7800&&a<0x7810){ int r=a&15; if(r==8){ m->dma_mode=v; m->dma_msb=0; } else if(r<8){ u16*p=(r&1)?&m->dma_cnt[r>>1]:&m->dma_addr[r>>1]; if(m->dma_msb) *p=(*p&0xff)|(v<<8); else *p=(*p&0xff00)|v; m->dma_msb^=1; } return; }
  switch(a){
  case 0x7D82: m->flip=v&1; break;
  case 0x7D84: m->nmi_mask=v&1; if(!(v&1)) m->nmi_pend=0; break;
  case 0x7D85: if((v&1)&&!m->drq&&(m->dma_mode&3)==3) dma_run(m); m->drq=v&1; break;
  case 0x7D86: m->palA=v&1; break; case 0x7D87: m->palB=v&1; break;
  default: break; } }
#ifndef RDHOOK
#define RDHOOK(a)
#define WRHOOK(a)
#endif
static inline u8 RD(M*m,u16 a){ RDHOOK(a); if(a<0x5000) return ROM[a]; if(a>=0x6000&&a<0x6C00) return m->ram[a-0x6000]; if((a&0xFC00)==0x7400) return m->vid[a-0x7400]; return io_rd(m,a); }
static inline void WR(M*m,u16 a,u8 v){ WRHOOK(a); if(a>=0x6000&&a<0x6C00) m->ram[a-0x6000]=v; else if((a&0xFC00)==0x7400) m->vid[a-0x7400]=v; else if(a>=0x7000) io_wr(m,a,v); }
static inline u8 IN(M*m,u16 a){return 0xff;} static inline void OUT(M*m,u16 a,u8 v){}
#include "z80core.inc"
static void rom_load(void){ const char*d=getenv("DKROM"); char p[512]; static const char*n[4]={"c_5et_g.bin","c_5ct_g.bin","c_5bt_g.bin","c_5at_g.bin"};
  for(int i=0;i<4;i++){ snprintf(p,sizeof p,"%s/%s",d?d:"rom",n[i]); FILE*f=fopen(p,"rb"); if(!f||fread(ROM+i*0x1000,1,0x1000,f)!=0x1000){ fprintf(stderr,"cannot read %s\n",p); exit(2);} fclose(f);} z80_tables(); }
static void dk_reset(M*m,u8 dsw){ memset(m,0,sizeof *m); m->dsw=dsw; m->z.sp.w=0xffff; m->z.af.w=0xffff; }
// Run up to the next vblank edge. The idle loop at 02BD is fast-forwarded only when two
// consecutive passes were identical, so the result equals plain stepping (checked by 'selftest').
static int dk_noskip;
static void dk_frame(M*m){
  int last=-1,lastlen=-1; 
  while(m->cyc<FRAME_CYC){
    if(m->nmi_pend){ m->nmi_pend=0; m->cyc+=z80_nmi(m); }
    if(m->z.pc.w==0x02BD && !dk_noskip){
      if(RAMB(m,0x6383)==RAMB(m,0x601A) && (m->ram[0x60*0+0xC0+(RAMB(m,0x60B1)-0xC0)]&0x80)){
        int len= last>=0? m->cyc-last : -1;
        if(len>0&&len==lastlen){ int k=(FRAME_CYC-1-m->cyc)/len; if(k>0){ RAMB(m,0x6019)+=k; m->cyc+=k*len; } last=lastlen=-1; }
        else { lastlen=len; last=m->cyc; }
      } else last=lastlen=-1;
    }
    m->cyc+=z80_step(m);
  }
  m->cyc-=FRAME_CYC; m->frame++;
  if(m->nmi_mask) m->nmi_pend=1; else m->lag++;
}
enum { J_R=1,J_L=2,J_U=4,J_D=8,J_J=16 };
#define IN2_COIN 0x80
#define IN2_P1 4
#define IN2_P2 8
#endif
