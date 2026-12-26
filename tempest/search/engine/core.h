// Tempest (Atari 1981, set tempest1): emulator, cycle model of MAME 0.289.
// Our own code. The behaviour of the hardware (timing, processor, sound chips, vector generator, mathbox, score memory) is written after these files
// of MAME 0.289 (https://github.com/mamedev/mame, tag mame0289), all BSD-3-Clause; the mathbox and the vector generator follow them step by step:
//   atari/tempest.cpp       Brad Oliver, Bernd Wiebelt, Allard van der Bas
//   atari/mathbox.cpp       Eric Smith
//   video/avgdvg.cpp        Mathis Rosenhauer (thanks to Eric Smith, Brad Oliver, Bernd Wiebelt, Aaron Giles, Andrew Caldwell)
//   sound/pokey.cpp         Brad Oliver, Eric Smith, Juergen Buchmueller
//   cpu/m6502               Olivier Galibert
//   machine/er2055.cpp, machine/watchdog.cpp, emu/schedule.cpp, diexec.cpp, ioport.cpp, screen.cpp, video.cpp   Aaron Giles
//   emu/sound.cpp           O. Galibert, Aaron Giles
// The full list, the conditions and the disclaimer are in LICENSE-MAME.txt beside this file and must stay with it.
// Time unit: CPU cycles (12.096 MHz / 8). "8" = eighths of a cycle.
#include <stdint.h>
#include <string.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64; typedef int32_t s32; typedef int16_t s16; typedef int64_t s64;
#ifndef FN
#define FN static inline
#define FNN static __attribute__((noinline))
#define ROM g_rom
#define PROM g_prom
#define P17 g_p17
#define P9 g_p9
static u8 g_rom[0x10000], g_prom[256], g_p17[0x1ffff], g_p9[0x1ff];
#endif
#define NEVER (~0ull)
typedef struct { u8 a,x,y,s,n,z,cf,vf,df,i; } Rg; // processor registers; n bit 7 = N, z==0 = Z
typedef struct {
 u64 c, ev;                       // next access cycle; next event
 u64 e_irq,e_frm,e_ln0,e_snd,e_wd,e_avg,e_hlt; // event cycles
 u64 avg8, hlt8, win8;            // exact expiry in eighths
 u64 avg0, hlt0;                  // cycle at which that timer chain was started
 u64 pt[2], pon[2], pend[2];      // pokey: time reached, time switched on, pot scan end
 u32 frame;
 u16 pc; Rg g; u8 irq, win, dead, stop, inirq;
 u8 sk[2], ctl[2], allpot[2], potc[2];
 // inputs. b bits: 1 coin 2 start1 4 fire 8 zap 16 start2; k knob 0..15
 u8 in_b,in_k, pend_b, live_b, knob, psel;
 // avg
 u16 apc, dvx, dvy, stk[4]; s32 tim; u8 sp, lat, op, halt, shalt, dvy12, bins;
 // mathbox
 s16 r[16]; s16 res;
 // earom
 u8 eac, eaa, ead; u8 ea[64];
#ifdef __CUDACC_RTC__
 Lane ram, vram; // interleaved memory of a graphics card; that program is not included
#else
 u8 ram[0x800]; u8 vram[0x1000];
#endif
} S;
FN u64 minu(u64 a,u64 b){ return a<b?a:b; }
FN u64 maxu(u64 a,u64 b){ return a>b?a:b; }
// MAME counts the cycles of a slice as (attoseconds>>9)/1291749338. A vector generator timer that is due after a whole number of
// cycles (M) lies 7 attoseconds per cycle early (seen from its chain start c0), the division is 319 attoseconds per cycle generous:
// a slice that starts at L reaches M only if 319*(M-L) >= 7*(M-c0), otherwise it stops one cycle earlier.
FN int reach(u64 M,u64 L,u64 c0){ s64 k=(s64)(M-L); return k>=2 && 319*k>=7*(s64)(M-c0); }
FN u64 evn(const S*s,u64 L,u64 e8,u64 c0){ u64 M=e8>>3; return (e8&7)? M : (!s->win && reach(M,L,c0))? M : M-1; }
FN void setev(S*s){ s->ev=minu(minu(minu(s->e_irq,s->e_frm),minu(s->e_ln0,s->e_snd)),minu(minu(s->e_wd,s->e_avg),s->e_hlt)); }

// ---- vector generator state machine (one timer slice), avgdvg.cpp run_state_machine
FN u8 vrd(const S*s,u32 a){ a+=0x2000; if(a<0x3000) return s->vram[a&0xfff]; if(a<0x4000) return ROM[a]; return 0; }
#define OP0 (s->op&1)
#define OP1 ((s->op>>1)&1)
#define OP2 ((s->op>>2)&1)
FNN void avg_run(S*s){ // starts at time avg8
 int cy=0; u8 d;
 while(cy<10000){
#ifdef AVGFAST
  if(s->lat==0x10 && s->halt){ cy+=(10000-cy+7)/8*8; break; } // halted: idles
  // whole instructions at once while the slice cannot end inside one
  if((s->lat==0||(s->lat==0xe&&s->op>=5)) && cy<10000-64 && !s->halt){ u32 p=s->apc; int k;
   for(;;){ // here the next state is 9 (latch1)
    u32 q=p+0x2000; if(q>=0x3ffc||(q>=0x2ffc&&q<0x3000)||(p&1)) break;
#ifdef __CUDACC_RTC__
    Two m; m.v= q<0x3000 ? s->vram.w(q&0xfff) : (u32)ROM[q]|ROM[q+1]<<8|ROM[q+2]<<16|(u32)ROM[q+3]<<24;
#else
    const u8*m= q<0x3000 ? s->vram+(q&0xfff) : ROM+q;
#endif
    u32 d=m[1]; int op=d>>5;
    if(op==1) break;
    if(op==0||op==2){ u32 y,x,z; if(s->tim) break;
     if(op==0){ y=(d&0x1f)<<8|m[0]; x=(m[3]&0x1f)<<8|m[2]; p+=4; } else { y=(d&0x1f)<<8; x=(m[0]&0x1f)<<8; p+=2; }
     z=((y^(y<<1))|(x^(x<<1)))&0x1fff; int n= z? __builtin_clz(z)-19 : 16; n+=s->bins;
     if(op==0){ k=0x8000>>n; if(!k) k=1; cy+=56+k; } else { k=0x100>>n; if(!k) k=1; cy+=40+k; }
     s->op=op; if(cy>=10000){ s->lat=0xf; s->apc=p; goto slice_end; } cy+=8; s->lat=0; }
    else if(op==3){ if(d&0x10) s->bins=d&7; p+=2; cy+=56; s->op=op; s->lat=0; }
    else if(op==4){ if(s->tim) break; u32 y=(d&0x1f)<<8|m[0], z=(y^(y<<1))&0x1fff; int n= z? __builtin_clz(z)-19 : 16; k=0x8000>>n; if(!k) k=1;
     p+=2; cy+=32+k; s->op=op; if(cy>=10000){ s->lat=0xf; s->apc=p; goto slice_end; } cy+=8; s->lat=0; }
    else { u32 y=(d&0x1f)<<8|m[0]; p+=2; s->op=op;
     if(op==5){ s->stk[s->sp&3]=p; s->sp=(s->sp+1)&0xf; p=(y<<1)&0xffff; cy+=40; }
     else if(op==6){ s->sp=(s->sp-1)&0xf; p=s->stk[s->sp&3]; cy+=32; }
     else { p=(y<<1)&0xffff; cy+=24; }
     s->lat=0xe; }
    if(cy>=10000-64) break;
   }
   s->apc=p; if(cy>=10000) break; }
#endif
  s->lat=(s->lat&0x10)|(PROM[(((s->lat>>4)^1)<<7)|(s->op<<4)|(s->lat&0xf)]&0xf);
  if(s->lat&8){
   d=vrd(s,s->apc^1);
   switch(s->lat&7){
   case 0: s->dvy=(s->dvy&0x1f00)|d; s->apc++; break;
   case 1: s->dvy12=(d>>4)&1; s->op=d>>5; s->dvy=(s->dvy12<<12)|((d&0xf)<<8); s->dvx=0; s->apc++; break;
   case 2: s->dvx=(s->dvx&0x1f00)|d; s->apc++; break;
   case 3: s->dvx=(((d>>4)&1)<<12)|((d&0xf)<<8)|(s->dvx&0xff); s->apc++; break;
   case 4: if(OP0) s->stk[s->sp&3]=s->apc; else { int i=0;
     while((((s->dvy^(s->dvy<<1))&0x1000)==0)&&(((s->dvx^(s->dvx<<1))&0x1000)==0)&&(i++<16)){
      s->dvy=(s->dvy&0x1000)|((s->dvy<<1)&0x1fff); s->dvx=(s->dvx&0x1000)|((s->dvx<<1)&0x1fff); s->tim>>=1; s->tim|=0x4000|(OP1<<7); }
     if(OP1) s->tim&=0xff; } break;
   case 5: if(!OP2){ for(int i=s->bins;i>0;i--){ s->tim>>=1; s->tim|=0x4000|(OP1<<7); } if(OP1) s->tim&=0xff; }
     else s->sp=(OP1? s->sp-1 : s->sp+1)&0xf; break;
   case 6: if(OP2){ if(OP0) s->apc=s->dvy<<1; else s->apc=s->stk[s->sp&3]; } else if(s->dvy12) s->bins=(s->dvy>>8)&7; break;
   case 7: { int k=0; s->halt=OP0;
     if(!OP0&&!OP2){ k=OP1? 0x100-(s->tim&0xff) : 0x8000-s->tim; s->tim=0; }
     if(OP2){ k=0x8000-s->tim; s->tim=0; }
     cy+=k; } break;
   } }
  if(s->halt && !(s->lat&0x10)){ s->hlt8=s->avg8+cy; s->hlt0=s->avg0; s->e_hlt=0; }
  s->lat=(s->halt<<4)|(s->lat&0xf); cy+=8;
 }
#ifdef AVGFAST
 slice_end:
#endif
 s->avg8+=cy; s->e_avg=0;
}
#undef OP0
#undef OP1
#undef OP2

// ---- pokey time keeping: the CPU sees the pokeys as they were at the last scheduler boundary
FN void newslice(S*s,u64 L){ if(s->e_avg!=NEVER) s->e_avg=evn(s,L,s->avg8,s->avg0); if(s->e_hlt!=NEVER) s->e_hlt=evn(s,L,s->hlt8,s->hlt0); setev(s); }
FN void psync0(S*s,u64 c){ // CPU access at cycle c forces a resync
 if(s->win){ s->pt[0]=s->pt[1]=c+1; if(8*(c+1)>=s->win8) s->win=0; return; }
 // a pokey that is scanning its pots stops the scheduler after every clock, so the resync lands one clock earlier
 if(s->pt[0]<s->pend[0]){ u64 t=maxu(c,s->pt[0]+1); s->pt[0]=t; s->pt[1]=maxu(s->pt[1],t); }
 else { s->pt[0]=c+1; s->pt[1]= s->pt[1]<s->pend[1] ? maxu(c,s->pt[1]+1) : c+1; }
}
FN void psync(S*s,u64 c){ psync0(s,c); newslice(s,c+1); }
FN void at_avg(S*s,u64 n,u64 e8,u64 c0){ // both pokeys at a vector generator timer
 u64 a=n,b=n,M=e8>>3; int sa=s->pt[0]<s->pend[0], sb=s->pt[1]<s->pend[1];
 if(!(e8&7) && n==M){ u64 p0= sa? s->pend[0]:s->pt[0], p1= sb? s->pend[1]:s->pt[1]; if(sa) p1=maxu(p1,p0);
  a= reach(M,p0,c0)? M : M-1; b= (p1>p0||a==M)&&reach(M,p1,c0) ? M : M-1; }
 s->pt[0]=maxu(s->pt[0],a); s->pt[1]=maxu(s->pt[1],b); if(s->win && e8>=s->win8) s->win=0; }
FN void at_time(S*s,u64 n,u64 e8){ s->pt[0]=maxu(s->pt[0],n); s->pt[1]=maxu(s->pt[1],n); if(s->win && e8>=s->win8) s->win=0; }
FN void see(S*s,u64 c){ if(s->win) s->pt[0]=s->pt[1]=c; }
FN u8 in1(const S*s){ return 0xf0|(s->psel?0:s->knob); }
FN u8 in2(const S*s){ u8 b=s->live_b, v=0x87; if(!(b&2)) v|=0x20; if(!(b&16)) v|=0x40; if(s->psel) v|=0x18; else { if(!(b&8)) v|=8; if(!(b&4)) v|=0x10; } return v; }
FN u8 pk_rd(S*s,int i,int r,u64 c){
 u8 v=0xff; see(s,c); u64 t=s->pt[i]; int on=s->sk[i]&3;
 switch(r){
 case 8: { u8 ap= (on? t>=s->pend[i] : s->potc[i]==228) ? 0xff : s->allpot[i]; v= on? ap^0xff : ap; } break;
 case 10: { u64 k= on? t-s->pon[i] : 0; v = (s->ctl[i]&0x80)? P9[k%0x1ff] : P17[k%0x1ffff]; } break;
 case 9: v=9; break;
 case 14: v=0xff^8; break;
 case 15: v=0xff; break;
 default: if(r<8){ v= s->allpot[i]&(1<<r) ? 0 : t>=s->pend[i] ? 228 : 228-(s->pend[i]-t); } break; }
 psync(s,c); return v;
}
FN void pk_wr(S*s,int i,int r,u8 v,u64 c){
 see(s,c); psync(s,c); u64 t=s->pt[i];
 switch(r){
 case 8: s->ctl[i]=v; break;
 case 11: if(s->sk[i]&3){ s->allpot[i]= i? in2(s):in1(s); s->pend[i]=t+228; } break;
 case 14: if(v) s->dead=4; break;
 case 15: if(v==s->sk[i]) break;
  if(!(v&3)){ if(s->sk[i]&3){ s->potc[i]= s->pend[i]>t ? 228-(s->pend[i]-t) : 228; } s->pend[i]=0; }
  else { if((v&0xfc)!=4) s->dead=5; if(!(s->sk[i]&3)){ s->pon[i]=t; s->pend[i]= s->potc[i]<228 ? t+228-s->potc[i] : 0; } }
  s->sk[i]=v; break; }
}
// ---- mathbox.cpp go_w
FNN void mb_go(S*s,int o,u8 d){
 s16*R=s->r; s32 t; s16 q; int msb;
#define LO(n) s->res=R[n]=(R[n]&0xff00)|d
#define HI(n) s->res=R[n]=(R[n]&0x00ff)|(d<<8)
 switch(o){
 case 0x00: LO(0); break; case 0x01: HI(0); break; case 0x02: LO(1); break; case 0x03: HI(1); break;
 case 0x04: LO(2); break; case 0x05: HI(2); break; case 0x06: LO(3); break; case 0x07: HI(3); break;
 case 0x08: LO(4); break; case 0x09: HI(4); break; case 0x0a: LO(5); break; case 0x0c: s->res=R[6]=d; break;
 case 0x15: LO(7); break; case 0x16: HI(7); break; case 0x1a: LO(8); break; case 0x1b: HI(8); break;
 case 0x0d: LO(10); break; case 0x0e: HI(10); break; case 0x0f: LO(11); break; case 0x10: HI(11); break;
 case 0x17: s->res=R[7]; break; case 0x19: s->res=R[8]; break; case 0x18: s->res=R[9]; break;
 case 0x0b: R[5]=(R[5]&0xff)|(d<<8); R[15]=(s16)0xffff; R[4]-=R[2]; R[5]-=R[3];
 step_048:
  t=((s32)R[0])*((s32)R[4]); R[12]=t>>16; R[14]=t&0xffff;
  t=((s32)-R[1])*((s32)R[5]); R[7]=t>>16; q=t&0xffff;
  R[7]+=R[12]; R[14]=(R[14]>>1)&0x7fff; R[12]=(q>>1)&0x7fff; q=R[12]+R[14]; if(q<0) R[7]++;
  s->res=R[7]; if(R[15]<0) break; R[7]+=R[2]; /* fallthrough */
 case 0x12:
  t=((s32)R[1])*((s32)R[4]); R[12]=t>>16; R[9]=t&0xffff;
  t=((s32)R[0])*((s32)R[5]); R[8]=t>>16; q=t&0xffff;
  R[8]+=R[12]; R[9]=(R[9]>>1)&0x7fff; R[12]=(q>>1)&0x7fff; R[9]+=R[12]; if(R[9]<0) R[8]++; R[9]=(s16)((u16)R[9]<<1);
  s->res=R[8]; if(R[15]<0) break; R[8]+=R[3]; R[9]&=0xff00; /* fallthrough */
 case 0x13: R[12]=R[9]; q=R[8]; goto step_0bf;
 case 0x14: R[12]=R[10]; q=R[11];
 step_0bf:
  R[14]=R[7]^q; R[13]=q;
  if(q>=0) q=R[12]; else { R[13]=-q-1; q=-R[12]-1; if((q<0)&&((q+1)<0)) R[13]++; q++; }
  if(R[7]>=0) R[12]=R[7]; else R[12]=-R[7];
  R[15]=R[6];
  do { R[13]-=R[12]; msb=((q&0x8000)!=0); q=(s16)((u16)q<<1); if(R[13]>=0) q++; else R[13]+=R[12]; R[13]=(s16)((u16)R[13]<<1); R[13]+=msb; } while(--R[15]>=0);
  s->res= R[14]>=0 ? q : -q; break;
 case 0x11: R[5]=(R[5]&0xff)|(d<<8); R[15]=0; goto step_048;
 case 0x1c: R[5]=(R[5]&0xff)|(d<<8);
  do { R[14]=(R[4]+R[7])>>1; R[15]=(R[5]+R[8])>>1;
   if((R[11]<R[14])&&(R[15]<R[14])&&((R[14]+R[15])>=0)){ R[7]=R[14]; R[8]=R[15]; } else { R[4]=R[14]; R[5]=R[15]; } } while(--R[6]>=0);
  s->res=R[8]; break;
 case 0x1d: R[3]=(R[3]&0xff)|(d<<8); R[2]-=R[0]; if(R[2]<0) R[2]=-R[2]; R[3]-=R[1]; if(R[3]<0) R[3]=-R[3]; /* fallthrough */
 case 0x1e: if(R[3]>=R[2]){ R[12]=R[2]; R[13]=R[3]; } else { R[13]=R[2]; R[12]=R[3]; } R[12]>>=2; R[13]+=R[12]; R[12]>>=1; s->res=R[13]=(R[12]+R[13]); break;
 }
#undef LO
#undef HI
}
// ---- earom, er2055.cpp. bits: CK 1 C1 2 C2 4 CS1 8 CS2 16
FN void ea_upd(S*s){ int m=s->eac&6; if(m==0) s->ea[s->eaa]&=s->ead; else if(m==4) s->ea[s->eaa]=0xff; }
FN void ea_ctl(S*s,u8 d){
 u8 o=s->eac, n=(o&1)|((d&4)?0:2)|((d&2)?4:0)|((d&8)?8:0)|16; s->eac=n;
 if((n&24)==24 && n!=o) ea_upd(s);
 o=s->eac; if(d&1) s->eac|=1; else s->eac&=~1;
 if((s->eac&24)==24 && s->eac!=o && !(d&1)){ if(s->eac&2) s->ead=s->ea[s->eaa]; ea_upd(s); }
}
// ---- memory
#ifndef LOGIO
#define LOGIO(t,a,v,c)
#endif
FNN u8 io_rd(S*s,u32 a,u64 c){
 if(a>=0x60c0&&a<0x60e0){ u8 v=pk_rd(s,(a>>4)&1,a&15,c); LOGIO("R",a,v,c) return v; }
 switch(a){
 case 0x0c00: { u8 v=0x3b|((s->live_b&1)?0:4); if(s->shalt) v|=0x40; if(c&0x100) v|=0x80; return v; }
 case 0x6050: return s->ead; case 0x6060: return s->res&0xff; case 0x6070: return (s->res>>8)&0xff; }
 return 0;
}
FNN void io_wr(S*s,u32 a,u8 v,u64 c){
 if(a>=0x4800) LOGIO("W",a,v,c)
 if(a>=0x60c0&&a<0x60e0){ pk_wr(s,(a>>4)&1,a&15,v,c); return; }
 if(a>=0x6080&&a<0x60a0){ mb_go(s,a&31,v); return; }
 if(a>=0x6000&&a<0x6040){ s->eaa=a&0x3f; s->ead=v; return; }
 switch(a){
 case 0x4800: s->apc=0; s->sp=0; s->halt=s->shalt=0; see(s,c); psync(s,c); s->avg8=8*c; s->avg0=c; avg_run(s); newslice(s,c+1); break;
 case 0x5000: see(s,c); psync(s,c); s->irq=0; s->e_wd=c+131072; setev(s); break;
 case 0x5800: s->lat=0; s->bins=0; s->halt=s->shalt=1; break;
 case 0x6040: ea_ctl(s,v); break;
 case 0x60e0: s->psel=v&4; break; }
}
#ifndef ON_OP
#define ON_OP(pc) // every interpreted instruction, see pclist.c
#endif
#ifndef ON_FRAME
#define ON_FRAME(s)
#endif
FNN void events(S*s,u64 c){
 while(s->ev<=c){ u64 n=s->ev;
  if(s->e_irq==n){ at_time(s,n,8*n); s->irq=1; s->e_irq+=6144; }
  else if(s->e_avg==n){ at_avg(s,n,s->avg8,s->avg0); avg_run(s); }
  else if(s->e_hlt==n){ at_avg(s,n,s->hlt8,s->hlt0); s->halt=s->shalt=1; s->e_hlt=NEVER; }
  else if(s->e_frm==n){ at_time(s,n,8*n); s->live_b=s->pend_b; ON_FRAME(s); s->pend_b=s->in_b; s->knob=s->in_k; s->frame++; s->stop=1; s->e_frm+=25200; s->e_ln0=n+2436; }
  else if(s->e_ln0==n){ at_time(s,n,8*n); s->e_ln0=NEVER; }
  else if(s->e_snd==n){ at_time(s,n,8*n); s->e_snd+=30240; }
  else { s->dead=1; s->e_wd=NEVER; }
  newslice(s,c); }
}
FN void trap(S*s,u64 c){ see(s,c); s->win=1; s->win8=8*c+1210; newslice(s,c+1); } // $AE1F read: 100 us of one-cycle scheduling
FN u8 rd(S*s,u32 a,u64 c){
 if(a<0x800) return s->ram[a];
 if(a>=0x9000||(a&0xf000)==0x3000){ if(a==0xae1f) trap(s,c); return ROM[a]; }
 if((a&0xf000)==0x2000) return s->vram[a&0xfff];
 return io_rd(s,a,c);
}
FN u8 peek(S*s,u32 a){
 if(a>=0x9000) return ROM[a]; if(a<0x800) return s->ram[a];
 if((a&0xf000)==0x3000) return ROM[a]; if((a&0xf000)==0x2000) return s->vram[a&0xfff];
 s->dead=6; return 0;
}
FN void wr(S*s,u32 a,u8 v,u64 c){
 if(a<0x800) s->ram[a]=v; else if((a&0xf000)==0x2000) s->vram[a&0xfff]=v; else if(a<0x9000) io_wr(s,a,v,c);
}
FN void power_on(S*s){
 memset(s,0,sizeof *s); memset(s->ea,0xff,64);
 s->e_irq=6144; s->e_frm=25200; s->e_ln0=2436; s->e_snd=30240; s->e_wd=131072; s->e_avg=s->e_hlt=NEVER; setev(s);
 s->g.x=0x80; s->g.z=0; s->g.i=1; s->g.s=0xfd; s->allpot[0]=0xf0; s->allpot[1]=0xff;
 s->pc=ROM[0xfffc]|ROM[0xfffd]<<8; s->c=8;
}
// ---- 6502
FN void adc(Rg*gp,u8 v){ u8 A=gp->a,c=gp->cf;
 if(!gp->df){ u32 t=A+v+c; gp->vf=((~(A^v)&(A^t))>>7)&1; gp->cf=t>>8; gp->a=gp->n=gp->z=t; return; }
 u8 al=(A&15)+(v&15)+c; if(al>9) al+=6; u8 ah=(A>>4)+(v>>4)+(al>15);
 u8 z=A+v+c; gp->z=z; gp->n= z&&(ah&8)?0x80:0; gp->vf=((~(A^v)&(A^(ah<<4)))>>7)&1;
 if(ah>9) ah+=6; gp->cf=ah>15; gp->a=(ah<<4)|(al&15); }
FN void sbc(Rg*gp,u8 v){ u8 A=gp->a,c=!gp->cf; u16 t=A-v-c;
 if(!gp->df){ gp->vf=(((A^v)&(A^t))>>7)&1; gp->cf=!(t&0xff00); gp->a=gp->n=gp->z=t; return; }
 u8 al=(A&15)-(v&15)-c; u8 ah=(A>>4)-(v>>4)-((int8_t)al<0); gp->z=t; gp->n=(u8)t?t&0x80:0; gp->vf=(((A^v)&(A^t))>>7)&1; gp->cf=!(t&0xff00);
 if((int8_t)al<0) al-=6; if((int8_t)ah<0) ah-=6; gp->a=(ah<<4)|(al&15); }
FN u8 getp(const Rg*gp){ return (gp->n&0x80)|(gp->vf<<6)|0x30|(gp->df<<3)|(gp->i<<2)|((gp->z==0)<<1)|gp->cf; }
FN void setp(Rg*gp,u8 p){ gp->n=p&0x80; gp->vf=(p>>6)&1; gp->df=(p>>3)&1; gp->i=(p>>2)&1; gp->z=!(p&2); gp->cf=p&1; }

#define NZ(v) (g.n=g.z=(v))
#define CMPR(r,v) do{ u32 t_=(r)-(v); g.cf=!(t_&0x100); g.n=g.z=t_; }while(0)
// T: make events due before the next access happen; only in the slow copy
#define F1 rd(s,pc,c)
#define ZP u32 a=F1; pc++; c++;
#define ZPX u32 a=(u8)(F1+g.x); pc++; c+=2;
#define ZPY u32 a=(u8)(F1+g.y); pc++; c+=2;
#define AB u32 a=rd(s,pc,c)|rd(s,(u16)(pc+1),c+1)<<8; pc+=2; c+=2;
#define ABI_R(r) u32 b=rd(s,pc,c)|rd(s,(u16)(pc+1),c+1)<<8; pc+=2; c+=2; u32 a=(b+(r))&0xffff; if((a^b)&0xff00){ T DUMMY((b&0xff00)|(a&0xff)) c++; }
#define ABI_W(r) u32 b=rd(s,pc,c)|rd(s,(u16)(pc+1),c+1)<<8; pc+=2; c+=2; u32 a=(b+(r))&0xffff; T DUMMY((b&0xff00)|(a&0xff)) c++;
#define IZX u8 q=F1+g.x; pc++; u32 a=s->ram[q]|s->ram[(u8)(q+1)]<<8; c+=4;
#define IZY_R u8 q=F1; pc++; u32 b=s->ram[q]|s->ram[(u8)(q+1)]<<8; c+=3; u32 a=(b+g.y)&0xffff; if((a^b)&0xff00){ T DUMMY((b&0xff00)|(a&0xff)) c++; }
#define IZY_W u8 q=F1; pc++; u32 b=s->ram[q]|s->ram[(u8)(q+1)]<<8; c+=3; u32 a=(b+g.y)&0xffff; T DUMMY((b&0xff00)|(a&0xff)) c++;
#define DUMMY(x) { u32 d_=(x); if(d_>=0x4000&&(d_<0x9000||d_==0xae1f)) (void)rd(s,d_,c); }
#define RV(v) T u8 v=rd(s,a,c); c++;
#define RZ(v) u8 v=s->ram[a]; c++;
#define WV(v) T wr(s,a,v,c); c++;
#define WZ(v) T s->ram[a]=v; c++;
#define PUSH(v) T s->ram[0x100|g.s]=(v); g.s--; c++;
#define BR(cond) { int8_t d=F1; pc++; c++; if(cond){ c++; u16 t=pc+d; if((t^pc)&0xff00) c++; pc=t; } } break;
#define GRP(op,imm,zp,zpx,ab,abx,aby,izx,izy) \
 case imm: { u8 v=F1; pc++; c++; op; } break; case zp: { ZP RZ(v) op; } break; case zpx: { ZPX RZ(v) op; } break; case ab: { AB RV(v) op; } break; \
 case abx: { ABI_R(g.x) RV(v) op; } break; case aby: { ABI_R(g.y) RV(v) op; } break; case izx: { IZX RV(v) op; } break; case izy: { IZY_R RV(v) op; } break;
#define RMWG(ex,zp,zpx,ab,abx) \
 case zp: { ZP RZ(v) c++; ex; WZ(v) } break; case zpx: { ZPX RZ(v) c++; ex; WZ(v) } break; \
 case ab: { AB RV(v) WV(v) ex; WV(v) } break; case abx: { ABI_W(g.x) RV(v) WV(v) ex; WV(v) } break;
#define ASL g.cf=v>>7; v<<=1; NZ(v)
#define LSR g.cf=v&1; v>>=1; NZ(v)
#define ROL { u8 o=g.cf; g.cf=v>>7; v=(v<<1)|o; NZ(v); }
#define ROR { u8 o=g.cf; g.cf=v&1; v=(v>>1)|(o<<7); NZ(v); }
#define BIT_ g.z=g.a&v; g.n=v&0x80; g.vf=(v>>6)&1;

// runs until a frame event has happened (s->stop) or the machine died; stops between instructions.
// AOT: file with the translated program (gen.py); it leaves to the interpreter whatever is near an event or touches the hardware.
#if defined(__CUDACC_RTC__) && defined(WARP)
// card, lanes of a warp together: only those with the deepest stack, then the lowest address, go one instruction on; all 32 lanes must call it
FN u32 warpmin(u32 k){ for(int d=16;d;d>>=1){ u32 o=__shfl_xor_sync(0xffffffffu,k,d); if(o<k) k=o; } return k; }
FN void run(S*s){
 int done=s->dead!=0;
 u16 pc=s->pc; u64 c=s->c; u8 op, ti; Rg g=s->g;
 if(!done) s->stop=0;
 if(!done&&s->inirq){ s->inirq=0; goto irq_body; }
 for(;;){
  __syncwarp(); { u32 k= done? 0xffffffffu : (u32)g.s<<16|pc, m=warpmin(k); if(m==0xffffffffu) return; if(k!=m) continue; }
 interp:
  op=peek(s,pc); pc++;
  if(c+7<=s->ev){
#define T
#include "ops.h"
#undef T
  } else {
#define T if(c>=s->ev) events(s,c);
#include "ops.h"
#undef T
  }
  ti=g.i;
 fetched: // c is the prefetch cycle
  c++; if(c>=s->ev) events(s,c);
  if(s->irq&&!ti){
   if(s->stop){ s->inirq=1; s->pc=pc; s->c=c; s->g=g; done=1; continue; }
 irq_body:
#define T if(c>=s->ev) events(s,c);
   if(pc==0xae1f){ T trap(s,c); }
   c++; PUSH(pc>>8) PUSH(pc) PUSH(getp(&g)&0xef)
#undef T
   c+=2; pc=ROM[0xfffe]|ROM[0xffff]<<8; g.i=1; ti=1; goto fetched;
  }
  if(s->stop||s->dead){ s->pc=pc; s->c=c; s->g=g; done=1; continue; }
  if(s->irq&&!g.i) goto interp; // interrupt waits for the end of the instruction after CLI
 }
}
#else
FN void run(S*s){
 u16 pc=s->pc; u64 c=s->c; u8 op, ti; Rg g=s->g;
 s->stop=0;
 if(s->inirq){ s->inirq=0; goto irq_body; }
 for(;;){
#ifdef AOT
#include AOT
#endif
 interp:
  ON_OP(pc) op=peek(s,pc); pc++;
  if(c+7<=s->ev){
#define T
#include "ops.h"
#undef T
  } else {
#define T if(c>=s->ev) events(s,c);
#include "ops.h"
#undef T
  }
  ti=g.i;
 fetched: // c is the prefetch cycle
  c++; if(c>=s->ev) events(s,c);
  if(s->irq&&!ti){
   if(s->stop){ s->inirq=1; s->pc=pc; s->c=c; s->g=g; return; }
 irq_body:
#define T if(c>=s->ev) events(s,c);
   if(pc==0xae1f){ T trap(s,c); }
   c++; PUSH(pc>>8) PUSH(pc) PUSH(getp(&g)&0xef)
#undef T
   c+=2; pc=ROM[0xfffe]|ROM[0xffff]<<8; g.i=1; ti=1; goto fetched;
  }
  if(s->stop||s->dead){ s->pc=pc; s->c=c; s->g=g; return; }
  if(s->irq&&!g.i) goto interp; // interrupt waits for the end of the instruction after CLI
 }
}
#endif
