/* Atari 2600 (6507 + RIOT + TIA) emulator, written for Barnstorming.
   TIA scope: colour-clock timing, HMOVE, RESPx, NUSIZ, GRPx (no VDEL), PF, REFP, and the two
   collision latches the game reads bit 7 of: P0-PF (CXP0FB) and P0-P1 (CXPPMM).
   Missiles, ball, sound and colours are not modelled: the game never branches on them. */
#ifndef EMU_H
#define EMU_H
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
typedef struct {
  uint8_t A,X,Y,S,P; uint16_t PC; int jam;
  uint8_t ram[128];
  uint8_t swcha,swchb,fire;     /* fire: 1=pressed */
  /* riot */
  int timer; int sub; int interval; int expired;
  /* tia */
  int hctr, line; int ext;      /* ext: hblank extended to 76 */
  int hmDelay;                  /* clocks until HMOVE takes effect, 0=none */
  int mvOn, mvClk;
  struct {int c,on,rc,sc,div,pend,chg; uint8_t grp,nusiz,ref,hm,moving; uint8_t grpN; int grpD; uint8_t hmN; int hmD;} p[2];
  uint32_t pf; uint8_t pf0,pf1,pf2,ctrlpf; int pfD; uint8_t pfR,pfV;
  uint8_t cxp0pf,cxpp; uint8_t vblank;
  uint64_t cyc;
} M;
extern uint8_t ROM[4096];
#ifdef EMU_PIXELS
extern uint8_t *PIX; /* 160 x 320: bit0 P0, bit1 P1, bit2 PF */
#endif
/* A player is drawn by two counters: rc counts clocks since the start decode (the first pixel comes at rc = 0, or 1 for wide
   players), sc is the bit being shown.  A size written while the player is being drawn (this game does so on one line, below the barn's
   roof) takes effect at a bit boundary and keeps sc; the timing of that follows what Stella does. */
static inline int pstart(int c,int n){return c==156||(c==12&&(n==1||n==3))||(c==28&&(n==2||n==3||n==6))||(c==60&&(n==4||n==6));}
static inline void ptick(M*m,int i){
  int c=m->p[i].c;
  if(pstart(c,m->p[i].nusiz&7)){m->p[i].on=1;m->p[i].rc=-5;m->p[i].sc=0;}
  else if(m->p[i].on){ int d=m->p[i].div,rc=++m->p[i].rc;
    if(d==1?rc>0:(rc>1&&(rc-1)%d==0))m->p[i].sc++;
    if(rc>=(d==1?0:1)&&m->p[i].chg>=0&&m->p[i].chg--==0)m->p[i].div=m->p[i].pend;
    if(m->p[i].sc>7)m->p[i].on=0; }
  m->p[i].c=c==159?0:c+1;
}
static inline int pbit(M*m,int i){ /* pixel output before this clock's tick */
  if(!m->p[i].grp||!m->p[i].on||m->p[i].rc<(m->p[i].div==1?0:1))return 0;
  int b=m->p[i].sc; if(!m->p[i].ref)b=7-b;
  return (m->p[i].grp>>b)&1;
}
static void psize(M*m,int i,uint8_t v,int blank){ /* NUSIZ write */
  int n=v&7,old=m->p[i].nusiz&7,prev=(m->p[i].c+159)%160,want=n==5?2:n==7?4:1; m->p[i].nusiz=v; m->p[i].pend=want;
  if(!m->p[i].on&&pstart(prev,n)){m->p[i].on=1;m->p[i].rc=-5;m->p[i].sc=0;}
  if(n!=old&&m->p[i].on&&m->p[i].rc+5<2&&!pstart((m->p[i].c-m->p[i].rc-5+159+160)%160,n))m->p[i].on=0;
  int d=m->p[i].div; if(want==d)return;
  if(!m->p[i].on){m->p[i].div=want;return;}
  int k=m->p[i].rc+5;
  if(d==1){ int lim=blank?4:3; if(k<lim)m->p[i].div=want; else m->p[i].chg=blank?(k<5):1; }
  else if(want==1){ int lim=blank?4:3; if(k<lim+2){m->p[i].div=1; if(k>=lim)m->p[i].rc--;} else m->p[i].chg=blank?0:1; }
  else if(m->p[i].rc<1||(blank&&m->p[i].rc%d==1))m->p[i].div=want;
  else m->p[i].chg=d-(m->p[i].rc-1)%d;
}
static void mkpf(M*m){
  uint32_t v=0;int i;
  for(i=0;i<4;i++)if(m->pf0>>(4+i)&1)v|=1u<<i;
  for(i=0;i<8;i++)if(m->pf1>>(7-i)&1)v|=1u<<(4+i);
  for(i=0;i<8;i++)if(m->pf2>>i&1)v|=1u<<(12+i);
  m->pf=v;
}
static inline void tia1(M*m){
  int h=m->hctr,i;
  if(m->hmDelay&&!--m->hmDelay){m->mvClk=0;m->mvOn=1;m->p[0].moving=m->p[1].moving=1;if(h<68)m->ext=1;}
  for(i=0;i<2;i++){
    if(m->p[i].grpD&&!--m->p[i].grpD)m->p[i].grp=m->p[i].grpN;
    if(m->p[i].hmD&&!--m->p[i].hmD)m->p[i].hm=m->p[i].hmN;
  }
  if(m->pfD&&!--m->pfD){if(m->pfR==0)m->pf0=m->pfV;else if(m->pfR==1)m->pf1=m->pfV;else m->pf2=m->pfV;mkpf(m);}
  int blank=h<(m->ext?76:68);
  if(m->mvOn&&!(h&3)){
    int any=0;
    for(i=0;i<2;i++){
      if(m->mvClk==((m->p[i].hm>>4)^8))m->p[i].moving=0;
      if(m->p[i].moving){any=1;if(blank)ptick(m,i);}
    }
    if(++m->mvClk>15||!any)m->mvOn=0;
  }
  if(!blank){
    int x=h-68;
    if(m->p[0].grp){
      int a=pbit(m,0);
      if(a){
        if(pbit(m,1))m->cxpp=0x80;
        int q=x>>2; if(q>=20)q=(m->ctrlpf&1)?39-q:q-20;
        if(m->pf>>q&1)m->cxp0pf=0x80;
      }
    }
#ifdef EMU_PIXELS
    if(PIX&&m->line<320){int q=x>>2;if(q>=20)q=(m->ctrlpf&1)?39-q:q-20;
      PIX[m->line*160+x]=pbit(m,0)|pbit(m,1)<<1|(m->pf>>q&1)<<2;}
#endif
    ptick(m,0);ptick(m,1);
  }
  if(++m->hctr==228){m->hctr=0;m->ext=0;m->line++;}
}
static inline void tick(M*m){ /* one cpu cycle */
  tia1(m);tia1(m);tia1(m); m->cyc++;
  if(m->expired)m->timer=(m->timer-1)&255;
  else if(m->sub--==0){m->sub=m->interval-1;if(m->timer--==0){m->timer=255;m->expired=1;}}
}
static uint8_t rd(M*m,uint16_t a){
  tick(m); a&=0x1FFF;
  if(a&0x1000)return ROM[a&0xFFF];
  if(!(a&0x80)){
    switch(a&15){
      case 2:return m->cxp0pf; case 7:return m->cxpp;
      case 12:return m->fire?0x00:0x80; case 13:return 0x80;
      default:return 0;
    }
  }
  if(!(a&0x200))return m->ram[a&127];
  if(!(a&4)){switch(a&3){case 0:return m->swcha;case 2:return m->swchb;default:return 0;}}
  if(a&1)return m->expired?0x80:0;
  {int v=m->timer; if(m->expired){/* reading INTIM after expiry restarts interval counting */m->expired=0;m->sub=m->interval-1;} return v;}
}
static void wr(M*m,uint16_t a,uint8_t v){
  tick(m); a&=0x1FFF;
  if(a&0x1000)return;
  if(a&0x80){
    if(!(a&0x200)){m->ram[a&127]=v;return;}
    if((a&0x14)==0x14){static const int iv[4]={1,8,64,1024};m->interval=iv[a&3];m->timer=v;m->sub=0;m->expired=0;}
    return;
  }
  switch(a&0x3F){
    case 0x00:break;
    case 0x01:m->vblank=v;break;
    case 0x02:while(m->hctr)tick(m);break; /* WSYNC: cpu halted to end of line */
    case 0x04:case 0x05:psize(m,a&1,v,m->hctr<(m->ext?76:68));break;
    case 0x0A:m->ctrlpf=v;break;
    case 0x0B:m->p[0].ref=v>>3&1;break; case 0x0C:m->p[1].ref=v>>3&1;break;
    case 0x0D:case 0x0E:case 0x0F:
      if(m->pfD){if(m->pfR==0)m->pf0=m->pfV;else if(m->pfR==1)m->pf1=m->pfV;else m->pf2=m->pfV;mkpf(m);}
      m->pfR=(a&0x3F)-0x0D;m->pfV=v;m->pfD=3;break;
    case 0x10:case 0x11:{int i=a&1;m->p[i].c=m->hctr<(m->ext?76:68)?(m->hctr>=73?158:159):157;if(m->p[i].on&&m->p[i].rc<-1)m->p[i].rc=m->p[i].c-162;break;}
    case 0x1B:case 0x1C:{int i=(a&0x3F)-0x1B;m->p[i].grpN=v;m->p[i].grpD=2;break;}
    case 0x20:case 0x21:{int i=a&1;m->p[i].hmN=v&0xF0;m->p[i].hmD=3;break;}
    case 0x2A:m->hmDelay=7;break;
    case 0x2B:for(int i=0;i<2;i++){m->p[i].hmN=0;m->p[i].hmD=3;}break;
    case 0x2C:m->cxp0pf=m->cxpp=0;break;
  }
}
#include "cpu.h"
#define R(m,a) ((m)->ram[(a)-0x80])
/* input byte: joystick bits active-high */
enum {IU=1,ID=2,IL=4,IR=8,IB=16,ILA=32,IRA=64,IRES=128,ISEL=256}; /* ILA/IRA: difficulty switch in position A */
static void setin(M*m,int in){
  m->swcha=0xFF;
  if(in&IU)m->swcha&=~0x10; if(in&ID)m->swcha&=~0x20; if(in&IL)m->swcha&=~0x40; if(in&IR)m->swcha&=~0x80;
  m->fire=!!(in&IB);
  m->swchb=0x3F; if(in&ILA)m->swchb|=0x40; if(in&IRA)m->swchb|=0x80; if(in&IRES)m->swchb&=~1; if(in&ISEL)m->swchb&=~2;
}
static void loadrom(const char*p){FILE*f=fopen(p,"rb");if(!f||fread(ROM,1,4096,f)!=4096){fprintf(stderr,"rom?\n");exit(1);}fclose(f);}
/* run to the top of the per-frame logic (just before the console switches are read) */
#define SYNCPC 0xF5EA
static void tosync(M*m){long n=0;do{step(m);if(m->jam||++n>200000){fprintf(stderr,"stuck pc=%04X jam=%d\n",m->PC,m->jam);exit(3);}}while((m->PC|0xE000)!=SYNCPC);}
static void power(M*m){memset(m,0,sizeof *m);m->S=0xFD;m->P=0x34;m->interval=1024;m->timer=0;for(int i=0;i<2;i++){m->p[i].div=m->p[i].pend=1;m->p[i].chg=-1;}setin(m,0);
  m->PC=ROM[0xFFC]|ROM[0xFFD]<<8;tosync(m);}
static void frame(M*m,int in){setin(m,in);m->line=0;tosync(m);}
#endif
