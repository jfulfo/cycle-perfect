// Donkey Kong (TKG-04) main board, own implementation.
// Our own code, hardware behaviour (memory map, clocks, DMA hookup, NMI mask) after MAME's dkong.cpp, dkong.h, dkong_v.cpp and i8257.cpp, BSD-3-Clause;
// copyright holders Couriersud (dkong) and Curt Coder, Carl (i8257). License text: LICENSE-MAME.txt.
#ifndef DK_H
#define DK_H
#include <stdio.h>
#include <stdlib.h>
#include "z80.h"
#ifdef WITH_SND
#include "snd.h"
#ifndef RELHOOK
#define RELHOOK(m,x) (x)
#endif
#define DMA_STALL(m,n) (RELHOOK(m,sl_dma(&(m)->s,(m)->frame,(m)->cyc+10,n))-((m)->cyc+13))
#endif
#ifdef NSET // -DNSET=4: a bundle of machines, one per setting (list SETS), fed with the same inputs. After every frame work RAM 6000-6AFF and video RAM must be equal in all of them; if not, the bundle is
// marked dead (6200 = 0, 600A = EE), so that every search tool drops it. M then begins with the machine of the first setting; the others are in alt.
#define M M1
#define dk_frame dk_frame1
#define dk_reset dk_reset1
#endif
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
#ifdef REALW
  u16 ipc; u16 vidn;                // start of the running instruction; video RAM accesses in the running idle round
#endif
  u32 frame;                       // vblanks seen
#ifdef WITH_SND
  SND s;
#endif
  u32 lag;                         // vblanks with the NMI masked
} M;
static u8 ROM[0x5000];
#ifdef WITH_SND
#define SNDW(m,a,v) snd_w(&(m)->s,(m)->frame,(m)->cyc+10,a,v)  /* every write here is LD (nn),A: it reaches the bus 10 cycles in */
#else
#define SNDW(m,a,v)
#endif
static u32 dk_badread;
#define RAMB(m,a) ((m)->ram[(a)-0x6000])
static u8 io_rd(M*m,u16 a){
  if(a>=0x7000&&a<0x7400) return m->spr[a-0x7000];
  if(a==0x7C00) return m->in0; if(a==0x7C80) return m->in1; if(a==0x7D00) return m->in2; if(a==0x7D80) return m->dsw;
  dk_badread++; return 0; }
#ifdef WITH_SND
#elif defined REALW
// Waits as READ in Nintendo's drawing TKG4-13; see check/real.cpp. Build with -DREALW. Settings from the environment: XW, NM, HV.
static __thread int g_xw=2,g_nm=1,g_hi=0; static int e_xw=2,e_nm=1,e_hv=304; static u32 g_rf=0; // env RF=frame: up to that frame the old fixed-wait model (8n+4, no video RAM waits)
static u8 g_free[2][192]; // [0] HV 304, [1] HV 288
static inline void setting(int xw,int nm,int hv){ g_xw=xw; g_nm=nm; g_hi=hv==288; } // for the calling thread; every new thread has to call it (setting0 = as in the environment)
static int e_ph=0; /* env PH: clock of the frame at which reset ends */ static inline void setting0(void){ setting(e_xw,e_nm,e_hv); }
#define DMA_STALL(m,n) ((n)*8+((m)->frame<g_rf?4:g_xw))
static void vwait(M*m);
#define VWAIT(m) vwait(m)
#elif !defined DMA_STALL
static u32 g_swf=~0u; static int g_w2=4; // env DKW2="frame wait": from this frame on the wait is 8n+wait instead of 8n+4 (a second value for the assumption)
#define DMA_STALL(m,n) ((n)*8+((m)->frame>=g_swf?g_w2:4))
#define HAS_W2
#else
static int g_stall_fn(M*m,int n);
#endif
static void dma_run(M*m){ // ch0 -> latch -> ch1, both armed
  u16 s=m->dma_addr[0], d=m->dma_addr[1]; int n=(m->dma_cnt[0]&0x3fff)+1;
  for(int i=0;i<n;i++){ u16 a=s+i,b=d+i; u8 v= (a>=0x6000&&a<0x6C00)?m->ram[a-0x6000]:0; if(b>=0x7000&&b<0x7400) m->spr[b-0x7000]=v; else if(b>=0x6000&&b<0x6C00) m->ram[b-0x6000]=v; }
  m->cyc+=DMA_STALL(m,n); }
static void io_wr(M*m,u16 a,u8 v){
  if(a>=0x7000&&a<0x7400){ m->spr[a-0x7000]=v; return; }
  if(a>=0x7800&&a<0x7810){ int r=a&15; if(r==8){ m->dma_mode=v; m->dma_msb=0; } else if(r<8){ u16*p=(r&1)?&m->dma_cnt[r>>1]:&m->dma_addr[r>>1]; if(m->dma_msb) *p=(*p&0xff)|(v<<8); else *p=(*p&0xff00)|v; m->dma_msb^=1; } return; }
  if(a==0x7C00||(a>=0x7D00&&a<0x7D08)||a==0x7D80||a==0x7D85||(a==0x7D84&&!(v&1))) SNDW(m,a,v);
  switch(a){
  case 0x7D82: m->flip=v&1; break;
  case 0x7D84: m->nmi_mask=v&1; if(!(v&1)) m->nmi_pend=0; break;
  case 0x7D85: if((v&1)&&!m->drq&&(m->dma_mode&3)==3) dma_run(m); m->drq=v&1; break;
  case 0x7D86: m->palA=v&1; break; case 0x7D87: m->palB=v&1; break;
  default: break; } }
#ifndef VWAIT
#define VWAIT(m)
#endif
#ifndef RDHOOK
#define RDHOOK(a)
#define WRHOOK(a)
#endif
static inline u8 RD(M*m,u16 a){ RDHOOK(a); if(a<0x5000) return ROM[a]; if(a>=0x6000&&a<0x6C00) return m->ram[a-0x6000]; if((a&0xFC00)==0x7400){ VWAIT(m); return m->vid[a-0x7400]; } return io_rd(m,a); }
static inline void WR(M*m,u16 a,u8 v){ WRHOOK(a); if(a>=0x6000&&a<0x6C00) m->ram[a-0x6000]=v; else if((a&0xFC00)==0x7400){ VWAIT(m); m->vid[a-0x7400]=v; } else if(a>=0x7000) io_wr(m,a,v); }
static inline u8 IN(M*m,u16 a){return 0xff;} static inline void OUT(M*m,u16 a,u8 v){}
#ifdef REALW
// clock inside the instruction at which T2 of the video RAM access begins (list taken from check/real.cpp over a whole movie; anything else stops the program)
static void vwait(M*m){ if(m->frame<g_rf) return; m->vidn=1; int o=ROM[m->ipc],k; switch(o){ case 0x12: case 0x7E: case 0x70: case 0x71: case 0x72: case 0x73: case 0x74: case 0x75: case 0x77: case 0x1A: k=5; break; case 0x32: case 0x3A: k=11; break; case 0x36: k=8; break;
  case 0xDD: case 0xFD: { int p=ROM[m->ipc+1]; if(p==0x36||(p>=0x70&&p<0x78&&p!=0x76)||(p<0x80&&(p&0xC7)==0x46)) k=17; else goto bad; break; }
  case 0xED: if(ROM[m->ipc+1]==0xB0||ROM[m->ipc+1]==0xA0){ k=12; break; } goto bad;
  default: bad: fprintf(stderr,"video RAM access by %02x %02x at %04x has no clock in the table\n",o,ROM[m->ipc+1],m->ipc); exit(3); }
  int c=(m->cyc+k)%FRAME_CYC; if(c<7680) return; c=(c-7680)%192; while(!g_free[g_hi][c]){ m->cyc++; if(++c==192) c=0; } }
#endif
#include "z80core.inc"
static void rom_load(void){
#ifdef REALW
  if(getenv("XW")) e_xw=atoi(getenv("XW")); if(getenv("PH")) e_ph=atoi(getenv("PH")); if(getenv("NM")) e_nm=atoi(getenv("NM")); if(getenv("HV")) e_hv=atoi(getenv("HV")); if(e_hv!=304&&e_hv!=288){ puts("HV is 304 or 288"); exit(2); } setting0();
  for(int q=0;q<2;q++) for(int i=0;i<192;i++){ int h=((q?288:304)+1+2*i)%384; g_free[q][i]=h>=258&&h<378; }
#ifdef NSET
  { extern void dk_env(void); dk_env(); }
#endif
  if(getenv("RF")) g_rf=atoi(getenv("RF"));
#define FRAME_END (m->frame<g_rf?FRAME_CYC-1:FRAME_CYC+g_nm)
#else
#define FRAME_END (FRAME_CYC-1)
#endif
#ifdef HAS_W2
  if(getenv("DKW2")) sscanf(getenv("DKW2"),"%u %d",&g_swf,&g_w2);
#endif
 const char*d=getenv("DKROM"); if(!d) d="rom"; char p[512]; static const char*n[4]={"c_5et_g.bin","c_5ct_g.bin","c_5bt_g.bin","c_5at_g.bin"};
  for(int i=0;i<4;i++){ snprintf(p,sizeof p,"%s/%s",d,n[i]); FILE*f=fopen(p,"rb"); if(!f||fread(ROM+i*0x1000,1,0x1000,f)!=0x1000){ fprintf(stderr,"cannot read %s\n",p); exit(2);} fclose(f);} z80_tables();
#ifdef WITH_SND
  snd_rom(d);
#endif
}
static void dk_reset(M*m,u8 dsw){ memset(m,0,sizeof *m); m->dsw=dsw; m->z.sp.w=0xffff; m->z.af.w=0xffff; m->z.ix.w=m->z.iy.w=0xffff;
#ifdef REALW
  m->cyc=e_ph;
#endif
#ifdef WITH_SND
  snd_reset(&m->s);
#endif
}
// Run up to the next vblank edge. The idle loop at 02BD is fast-forwarded only when two
// consecutive passes were identical, so the result equals plain stepping (checked by 'selftest').
#ifndef NMIHOOK
#define NMIHOOK(m)
#endif
static int dk_noskip;
static void dk_frame(M*m){
  int last=-1,lastlen=-1; 
  while(m->cyc<FRAME_END){ // MAME asserts the NMI one CPU cycle before the nominal frame end
    if(m->nmi_pend){ m->nmi_pend=0; m->cyc+=z80_nmi(m); NMIHOOK(m); }
    if(m->z.pc.w==0x02BD && !dk_noskip){
      if(RAMB(m,0x6383)==RAMB(m,0x601A) && (m->ram[0x60*0+0xC0+(RAMB(m,0x60B1)-0xC0)]&0x80)){
        int len= last>=0? m->cyc-last : -1;
#ifdef REALW
        if(m->vidn){ len=-1; m->vidn=0; } // a round that touched the video RAM may have waited: no fast-forward from it
#endif
        if(len>0&&len==lastlen){ int k=(FRAME_END-1-m->cyc)/len; if(k>0){ RAMB(m,0x6019)+=k; m->cyc+=k*len; } last=lastlen=-1; }
        else { lastlen=len; last=m->cyc; }
      } else last=lastlen=-1;
    }
#ifdef REALW
    m->ipc=m->z.pc.w;
#endif
    m->cyc+=z80_step(m);
  }
  m->cyc-=FRAME_CYC; m->frame++;
#ifdef WITH_SND
  sl_frame_end(&m->s,m->frame);
#endif

  if(m->nmi_mask) m->nmi_pend=1; else m->lag++;
}
#ifdef NSET
#undef M
#undef dk_frame
#undef dk_reset
typedef struct { M1; M1 alt[NSET-1]; u8 div; } M; // needs -fms-extensions
static const int SETS[12][3]={{2,1,304},{3,1,304},{2,2,304},{3,2,304},{4,1,304},{4,2,304},{2,1,288},{3,1,288},{2,2,288},{3,2,288},{4,1,288},{4,2,288}}; // XW, NM, HV
static u32 g_bf=0; // env BF=frame: up to that frame only the first machine runs (in the setting of the environment); there the others are made as copies of it and the bundle begins
// one frame in two parts: dk_first runs the first machine, dk_rest the others (they need in0..in2 of that frame) and compares; dk_rest returns 0 if the bundle is broken
static void dk_first(M*m){ if(m->div){ m->frame++; return; } if(m->frame<g_bf) setting0(); else setting(SETS[0][0],SETS[0][1],SETS[0][2]); dk_frame1((M1*)m); }
static int dk_rest(M*m){ if(m->div) return 0; if(m->frame<=g_bf){ if(m->frame==g_bf) for(int s=0;s<NSET-1;s++) m->alt[s]=*(M1*)m; return 1; }
  for(int s=1;s<NSET;s++){ M1*a=&m->alt[s-1]; a->in0=m->in0; a->in1=m->in1; a->in2=m->in2; setting(SETS[s][0],SETS[s][1],SETS[s][2]); dk_frame1(a);
    if(memcmp(m->ram,a->ram,0xB00)||memcmp(m->vid,a->vid,0x400)){ m->div=1; m->ram[0x200]=0; m->ram[0x0A]=0xEE; return 0; } }
  return 1; }
static void dk_frame(M*m){ dk_first(m); dk_rest(m); }
static void dk_reset(M*m,u8 dsw){ memset(m,0,sizeof *m); for(int s=0;s<NSET;s++){ M1*a=s?&m->alt[s-1]:(M1*)m; dk_reset1(a,dsw); } }
#endif
#ifndef NSET
#define dk_first dk_frame
#define dk_rest(m) 1
#else
void dk_env(void){ if(getenv("BF")) g_bf=atoi(getenv("BF")); }
#endif
enum { J_R=1,J_L=2,J_U=4,J_D=8,J_J=16 };
#define IN2_COIN 0x80
#define IN2_P1 4
#define IN2_P2 8
#endif
