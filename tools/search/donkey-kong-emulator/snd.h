// Our own code, hardware behaviour of the sound processor after MAME's mcs48.cpp and mcs48.h, BSD-3-Clause;
// copyright holders Dan Boris, Mirko Buffoni, Aaron Giles, Couriersud. License text: LICENSE-MAME.txt.
// Sound CPU (MCS-48, 8035 type) and MAME's time-slice scheduler, as far as they decide when the main CPU gets its bus back
// after the sprite DMA. The main CPU never reads anything from the sound board, so this is the only influence.
// The scheduler is modelled from its observable behaviour in MAME 0.289 (order main CPU, DMA chip, sound CPU; a slice ends at
// base+quantum, at the next timer, or where a device stopped early; whole cycles only). Times are attoseconds since the last vblank.
#ifndef SND_H
#define SND_H
typedef int64_t i64;
#define AS_MAIN 325520833333LL          // one main CPU cycle in MAME (1/3.072 MHz, rounded down)
#define AS_SND  2500000000000LL         // one sound CPU machine cycle (15 clocks at 6 MHz)
#define AS_FRAME (101376LL*162760416666LL)   // 384*264 pixels, pixel time rounded down
#define AS_QUANT 16666666666666LL       // 1/60000 s
#define AS_PERF  100000000000000LL      // 100 us of fine slices after every write to the DMA request latch
#define T_LINE(k) ((k)*384*162760416666LL)  // scan line k after vblank; MAME timers fire at lines 4 and 18 (found by fitting)
#ifndef LINES
#define LINES {4,18}
#endif
static const int TL[]=LINES;
#define NTL ((int)(sizeof TL/sizeof *TL))
#define T_NEXT(s) ((s)->tl<NTL?T_LINE(TL[(s)->tl]):AS_FRAME)
typedef struct {
  u8 ram[64]; u8 a,psw,p1,p2,timer,presc,t1h; u16 pc,a11; u8 f1,tmode,tflag,tovf,tirq,xirq,inprog,irq; // tmode 0 off 1 timer 2 counter
  u8 l175,l6h,vp2; u8 slack;
  i64 t;                                 // local time of the sound CPU
  i64 base,target; u8 open,tl;           // current slice; timers already fired in this frame
  i64 qexp; int mc;                      // fine-slice expiry; main CPU local time in cycles of this frame
  i64 moff;                              // time of main cycle 0 of this frame (rounding drift)
  u32 frame; u8 pt; i64 ptt;             // port 2 written: a zero-length timer is pending at ptt
} SND;
static u8 SROM[0x800],SDAT[0x800];
#ifndef SNDLOG
#define SNDLOG(s,a,d)
#endif
#define sR(n) s->ram[((s->psw&0x10)?24:0)+(n)]
static inline u8 s_f(SND*s){ u8 v=SROM[s->pc&0x7ff]; SNDLOG(s,s->pc,v); s->pc=(s->pc&0x800)|((s->pc+1)&0x7ff); return v; }
static inline int s_t1(SND*s){ return !((s->l6h>>4)&1); }
static inline int s_t0(SND*s){ return !((s->l6h>>5)&1); }
static inline u8 s_vp2(SND*s){ u8 v=(s->vp2&~0x20)|(((s->l6h>>3)&1)<<5); return v^0x20; }
static inline void s_burn(SND*s,int n){ s->t+=n*AS_SND; if(!s->tmode) return; int ov=0;
  if(s->tmode==2){ while(n--){ s->t1h=(s->t1h<<1)|s_t1(s); if((s->t1h&3)==2) if(++s->timer==0) ov=1; } }
  else { u8 o=s->timer; s->presc+=n; s->timer+=s->presc>>5; s->presc&=31; ov=o&&!s->timer; }
  if(ov){ s->tflag=1; if(s->tirq) s->tovf=1; } }
static inline void s_push(SND*s){ int sp=s->psw&7; s->ram[8+2*sp]=s->pc; s->ram[9+2*sp]=((s->pc>>8)&0x0f)|(s->psw&0xf0); s->psw=(s->psw&0xf8)|((sp+1)&7); }
static inline void s_pull(SND*s,int r){ int sp=(s->psw-1)&7; u8 h=s->ram[9+2*sp]; s->pc=s->ram[8+2*sp]|((h&0x0f)<<8); s->psw= r? (h&0xf0)|8|sp : (s->psw&0xf8)|sp; }
static inline void s_add(SND*s,u8 v,int c){ int r=s->a+v+c, h=(s->a&15)+(v&15)+c; s->psw=(s->psw&0x3f)|((r>>8)?0x80:0)|((h>>4)?0x40:0); s->a=r; }
static inline void s_jcc(SND*s,int c){ u16 pg=s->pc&0xf00; u8 o=s_f(s); if(c) s->pc=pg|o; }
static inline u8 s_movx(SND*s,u8 off){ u8 pg=s_vp2(s)&0x47; u8 v=(pg&0x40)?((s->l175&0x0f)^0x0f):SDAT[((pg&7)<<8)|off]; SNDLOG(s,0x8000|off,v); return v; }
static void s_step(SND*s){
  if(!s->inprog){
    if(s->irq&&s->xirq){ s_burn(s,2); s->inprog=1; s_push(s); s->pc=3; }
    else if(s->tovf&&s->tirq){ s_burn(s,2); s->inprog=1; s_push(s); s->pc=7; s->tovf=0; } }
  u8 op=s_f(s); static const u8 C2[256]={[0x02]=1,[0x03]=1,[0x08]=1,[0x09]=1,[0x0a]=1,[0x0c ... 0x0f]=1,[0x13]=1,[0x16]=1,[0x23]=1,[0x26]=1,[0x36]=1,[0x39]=1,[0x3a]=1,[0x3c ... 0x3f]=1,[0x43]=1,[0x46]=1,[0x53]=1,[0x56]=1,
    [0x76]=1,[0x80]=1,[0x81]=1,[0x83]=1,[0x86]=1,[0x88 ... 0x8a]=1,[0x8c ... 0x8f]=1,[0x90]=1,[0x91]=1,[0x93]=1,[0x96]=1,[0x98 ... 0x9a]=1,[0x9c ... 0x9f]=1,[0xa3]=1,[0xb0]=1,[0xb1]=1,[0xb3]=1,[0xb6]=1,[0xb8 ... 0xbf]=1,[0xc6]=1,[0xd3]=1,[0xe3]=1,[0xe6]=1,[0xe8 ... 0xef]=1,[0xf6]=1};
  int two=C2[op]||(op&0x1f)==4||(op&0x1f)==0x14||(op&0x1f)==0x12; s_burn(s,two?2:1); u8 v; int c;
  switch(op){
  case 0x02: s_burn(s,0); break;
  case 0x03: s_add(s,s_f(s),0); break; case 0x13: s_add(s,s_f(s),s->psw>>7); break;
  case 0x04: case 0x24: case 0x44: case 0x64: case 0x84: case 0xa4: case 0xc4: case 0xe4: case 0x14: case 0x34: case 0x54: case 0x74: case 0x94: case 0xb4: case 0xd4: case 0xf4: {
    u16 a=s_f(s)|((op&0xe0)<<3); if(op&0x10) s_push(s); s->pc=a|(s->inprog?0:s->a11); break; }
  case 0x05: s->xirq=1; break; case 0x15: s->xirq=0; break; case 0x25: s->tirq=1; break; case 0x35: s->tirq=0; s->tovf=0; break;
  case 0x07: s->a--; break; case 0x17: s->a++; break;
  case 0x08: s->a=0xff; break; case 0x09: s->a=0xff&s->p1; break; case 0x0a: s->a=s_vp2(s)&s->p2; break;
  case 0x10: case 0x11: s->ram[sR(op&1)&63]++; break; case 0x18 ... 0x1f: sR(op&7)++; break;
  case 0x12: case 0x32: case 0x52: case 0x72: case 0x92: case 0xb2: case 0xd2: case 0xf2: s_jcc(s,(s->a>>(op>>5))&1); break;
  case 0x16: c=s->tflag; s_jcc(s,c); s->tflag=0; break;
  case 0x20: case 0x21: v=s->a; s->a=s->ram[sR(op&1)&63]; s->ram[sR(op&1)&63]=v; break;
  case 0x23: s->a=s_f(s); break; case 0x26: s_jcc(s,!s_t0(s)); break; case 0x27: s->a=0; break;
  case 0x28 ... 0x2f: v=s->a; s->a=sR(op&7); sR(op&7)=v; break;
  case 0x30: case 0x31: { u8*p=&s->ram[sR(op&1)&63]; v=*p; *p=(v&0xf0)|(s->a&15); s->a=(s->a&0xf0)|(v&15); break; }
  case 0x36: s_jcc(s,s_t0(s)); break; case 0x37: s->a=~s->a; break;
  case 0x39: s->p1=s->a; break; case 0x3a: s->p2=s->a; s->vp2=s->p2; s->pt=1; break;
  case 0x40: case 0x41: s->a|=s->ram[sR(op&1)&63]; break; case 0x42: s->a=s->timer; break; case 0x43: s->a|=s_f(s); break; case 0x45: s->tmode=2; s->t1h=s_t1(s); break;
  case 0x46: s_jcc(s,!s_t1(s)); break; case 0x47: s->a=(s->a<<4)|(s->a>>4); break; case 0x48 ... 0x4f: s->a|=sR(op&7); break;
  case 0x50: case 0x51: s->a&=s->ram[sR(op&1)&63]; break; case 0x53: s->a&=s_f(s); break; case 0x55: s->tmode=1; s->presc=0; break;
  case 0x56: s_jcc(s,s_t1(s)); break;
  case 0x57: { if((s->a&15)>9||(s->psw&0x40)){ if(s->a>0xf9) s->psw|=0x80; s->a+=6; } if((s->a&0xf0)>0x90||(s->psw&0x80)){ s->a+=0x60; s->psw|=0x80; } break; }
  case 0x58 ... 0x5f: s->a&=sR(op&7); break; case 0x60: case 0x61: s_add(s,s->ram[sR(op&1)&63],0); break; case 0x62: s->timer=s->a; break; case 0x65: s->tmode=0; break;
  case 0x67: c=s->psw>>7; s->psw=(s->psw&0x7f)|((s->a&1)<<7); s->a=(s->a>>1)|(c<<7); break; case 0x68 ... 0x6f: s_add(s,sR(op&7),0); break;
  case 0x70: case 0x71: s_add(s,s->ram[sR(op&1)&63],s->psw>>7); break; case 0x76: s_jcc(s,s->f1); break; case 0x77: s->a=(s->a>>1)|(s->a<<7); break; case 0x78 ... 0x7f: s_add(s,sR(op&7),s->psw>>7); break;
  case 0x80: case 0x81: s->a=s_movx(s,sR(op&1)); break; case 0x83: s_pull(s,0); break; case 0x85: s->psw&=~0x20; break; case 0x86: s_jcc(s,s->irq); break;
  case 0x88: case 0x98: s_f(s); break; case 0x89: s->p1|=s_f(s); break; case 0x99: s->p1&=s_f(s); break; case 0x8a: s->p2|=s_f(s); s->vp2=s->p2; s->pt=1; break; case 0x9a: s->p2&=s_f(s); s->vp2=s->p2; s->pt=1; break;
  case 0x90: case 0x91: break; case 0x93: s->inprog=0; s_pull(s,1); break; case 0x95: s->psw^=0x20; break; case 0x96: s_jcc(s,s->a!=0); break; case 0x97: s->psw&=0x7f; break;
  case 0xa0: case 0xa1: s->ram[sR(op&1)&63]=s->a; break; case 0xa3: { u16 a=(s->pc&0xf00)|s->a; s->a=SROM[a&0x7ff]; SNDLOG(s,a,s->a); break; } case 0xa5: s->f1=0; break; case 0xa7: s->psw^=0x80; break; case 0xa8 ... 0xaf: sR(op&7)=s->a; break;
  case 0xb0: case 0xb1: s->ram[sR(op&1)&63]=s_f(s); break; case 0xb3: { u16 a=(s->pc&0xf00)|s->a; v=SROM[a&0x7ff]; SNDLOG(s,a,v); s->pc=(s->pc&0xf00)|v; break; } case 0xb5: s->f1^=1; break; case 0xb6: s_jcc(s,(s->psw>>5)&1); break; case 0xb8 ... 0xbf: v=s_f(s); sR(op&7)=v; break;
  case 0xc5: s->psw&=~0x10; break; case 0xc6: s_jcc(s,s->a==0); break; case 0xc7: s->a=s->psw|8; break; case 0xc8 ... 0xcf: sR(op&7)--; break;
  case 0xd0: case 0xd1: s->a^=s->ram[sR(op&1)&63]; break; case 0xd3: s->a^=s_f(s); break; case 0xd5: s->psw|=0x10; break; case 0xd7: s->psw=s->a&~8; break; case 0xd8 ... 0xdf: s->a^=sR(op&7); break;
  case 0xe3: { u16 a=0x300|s->a; s->a=SROM[a]; SNDLOG(s,a,s->a); break; } case 0xe5: s->a11=0; break; case 0xf5: s->a11=0x800; break; case 0xe6: s_jcc(s,!(s->psw>>7)); break; case 0xe7: s->a=(s->a<<1)|(s->a>>7); break;
  case 0xe8 ... 0xef: v=--sR(op&7); s_jcc(s,v!=0); break; case 0xf0: case 0xf1: s->a=s->ram[sR(op&1)&63]; break; case 0xf6: s_jcc(s,s->psw>>7); break;
  case 0xf7: c=s->psw>>7; s->psw=(s->psw&0x7f)|(s->a&0x80); s->a=(s->a<<1)|c; break; case 0xf8 ... 0xff: s->a=sR(op&7); break;
  default: break; }
}
static void snd_rom(const char*d){ char p[512]; const char*n[2]={"s_3i_b.bin","s_3j_b.bin"}; for(int i=0;i<2;i++){ snprintf(p,sizeof p,"%s/%s",d,n[i]); FILE*f=fopen(p,"rb"); if(!f||fread(i?SDAT:SROM,1,0x800,f)!=0x800){ fprintf(stderr,"cannot read %s\n",p); exit(2);} fclose(f);} }
static void snd_reset(SND*s){ memset(s,0,sizeof *s); s->p1=s->p2=0xff; s->vp2=0xff; s->psw=8; s->qexp=-1; }
// ---- slices ----
#define MT(s,c) ((i64)(c)*AS_MAIN+(s)->moff)
static inline void sl_roll(SND*s){ s->t-=AS_FRAME; s->base-=AS_FRAME; s->target-=AS_FRAME; s->ptt-=AS_FRAME; if(s->qexp>=0){ s->qexp-=AS_FRAME; if(s->qexp<0) s->qexp=0; } s->mc-=50688; s->moff+=50688*AS_MAIN-AS_FRAME; s->tl=0; s->frame++; }
static inline void sl_open(SND*s,i64 tm){ s->target=s->base+(s->qexp>=0?AS_MAIN:AS_QUANT); if(tm<s->target) s->target=tm; if(s->pt&&s->ptt<s->target) s->target=s->ptt; s->open=1; }
static inline void sl_timer_fired(SND*s){ if(s->qexp>=0&&s->base>=s->qexp) s->qexp=-1; } // the quantum list is only looked at after a timer
// finish the open slice at time T (already limited by the devices before the sound CPU)
static inline void sl_close(SND*s,i64 T){ if(T<s->base) T=s->base;
  i64 d=T-s->t; if(d>=AS_SND){ i64 e=s->t+d/AS_SND*AS_SND; while(s->t<e){ s_step(s); if(s->pt==1){ s->pt=2; s->ptt=s->t; if(s->t<e) T=s->t; break; } } if(s->t<T) T=s->t>s->base?s->t:s->base; }
  s->base=T; s->open=0;
  if(s->pt){ if(s->base>=s->ptt){ s->pt=0; if(s->qexp>=0&&s->base>=s->qexp) s->qexp=-1; } } }
// cycles completed by a device at main clock (local cycle mc) in a slice that ends at T
static inline int sl_cyc(SND*s,i64 T){ int c=T>s->moff?(T-s->moff)/AS_MAIN:-(int)((s->moff-T+AS_MAIN-1)/AS_MAIN); return c>s->mc?c:s->mc; }
static inline i64 sl_lim(SND*s,int tc,i64 T){ if(tc>s->mc){ i64 x=MT(s,tc); if(x<T) T=x; } s->mc=tc; return T; }
// run all slices that end before the main CPU gets past cycle c of machine frame f; an open slice may remain
static void sl_run(SND*s,u32 f,int c){
  for(;;){
    if(!s->open){ i64 tm=T_NEXT(s); if(s->base>=tm){ if(s->tl==NTL) sl_roll(s); else s->tl++; sl_timer_fired(s); continue; } sl_open(s,tm); }
    int tc=sl_cyc(s,s->target); if(tc>c+((i64)f-(i64)s->frame)*50688) return;
    sl_close(s,sl_lim(s,tc,s->target)); } }
static void sl_frame_end(SND*s,u32 f){ while(s->frame<f){ i64 tm=T_NEXT(s);
    if(!s->open){ if(s->base>=tm){ if(s->tl==NTL) sl_roll(s); else s->tl++; sl_timer_fired(s); continue; } sl_open(s,tm); }
    sl_close(s,sl_lim(s,sl_cyc(s,s->target),s->target)); } }
// main CPU writes at cycle c and its slice is cut; sync: a zero-length timer is set at that moment
static void sl_stop(SND*s,u32 f,int c,int sync){ sl_run(s,f,c); c+=((i64)f-(i64)s->frame)*50688; i64 x=MT(s,c);
  sl_close(s,sl_lim(s,c+3,s->target)); // it still finishes the write instruction
  if(sync){ while(s->base<x){ sl_open(s,x); sl_close(s,sl_lim(s,sl_cyc(s,s->target),s->target)); } sl_timer_fired(s); } }
static void snd_w(SND*s,u32 f,int c,u16 a,u8 v){
  if(a>=0x7D00&&a<0x7D08){ sl_run(s,f,c); int k=a&7; s->l6h=(s->l6h&~(1<<k))|((v&1)<<k); return; }
  sl_stop(s,f,c,a!=0x7D85);
  if(a==0x7C00) s->l175=v; else if(a==0x7D80) s->irq=v!=0; else if(a==0x7D85){ i64 x=MT(s,c+((i64)f-(i64)s->frame)*50688)+AS_PERF; if(x>s->qexp) s->qexp=x; } }
// DMA of n bytes requested at cycle c: returns the cycle at which the main CPU runs again
static int sl_dma(SND*s,u32 f,int c,int n){ int off=((i64)f-(i64)s->frame)*50688; int r=c+off+4+8*n;
  for(;;){ i64 tm=T_NEXT(s); if(!s->open){ if(s->base>=tm){ if(s->tl==NTL) return -1; s->tl++; sl_timer_fired(s); continue; } sl_open(s,tm); }
    int tc=sl_cyc(s,s->target); i64 T=sl_lim(s,tc,s->target); if(tc>r){ i64 x=MT(s,r+1); if(x<T) T=x; sl_close(s,T); sl_timer_fired(s); return tc-off; }
    sl_close(s,T); } }
#endif
