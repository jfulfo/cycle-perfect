// Native model of everything that moves Jumpman on the rivet screen (hammer and fires left out;
// the two static "black squares" beside Kong are kept). Written from the behaviour of the
// routines at 1AC3, 1A33, 2A85, 1F46, 2808, 1E57. Checked against the ROM by difftest.c.
#ifndef MODEL_H
#define MODEL_H
#include <stdint.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
typedef struct { u8 x,xf,y,yf,dxh,dxl,vh,vl,t,jmp,land,apex,far,onl,tog,mv,lt,lb,y0,ind,mask,alive; } S; // mask: bit set = rivet present
#define NLAD 14
// x, top and bottom of the ladders: read from the list that the game itself makes in work RAM (6300, 6315, 632A) when mk_start has set up the screen
static u8 LX[NLAD],LT[NLAD],LB[NLAD];
static void read_ladders(M*m){ for(int i=0;i<NLAD;i++){ LX[i]=RAMB(m,0x6300+i); LT[i]=RAMB(m,0x6315+i); LB[i]=RAMB(m,0x632A+i); } }
#define mk_start(m,...) (mk_start(m,__VA_ARGS__),read_ladders(m))
static u8 TILE0[32][32]; // [row][col], col = x>>3; as drawn by the game with all rivets present
static int use_squares=1; static int getenv_noholes=0;
// rivet bit: 2*row + side (row 0 = top), as computed at 1A54-1A7A
static inline u8 tile(const S*s,u8 x,u8 y){ int c=x>>3,r=y>>3;
  if(!getenv_noholes && (c==9||c==22)){ int k=-1; if(r>=10&&r<=12)k=0; else if(r>=15&&r<=17)k=2; else if(r>=20&&r<=22)k=4; else if(r>=25&&r<=27)k=6; if(k>=0&&!((s->mask>>(k+(c==22)))&1)) return 0x10; }
  return TILE0[r][c]; }
static inline int solid(u8 t){ return t>=0xB0&&(t&15)<8; }
static inline void phys(S*s){ int a=s->xf+s->dxl; s->xf=a; s->x=s->x+s->dxh+(a>>8);
  u16 h=((s->y<<8)|s->yf)-((s->vh<<8)|s->vl)+(u16)((2*s->t+1)*8); s->y=h>>8; s->yf=h; s->t++; }
// 2B9B: 0 = free, 1 = landed (y set), 2 = side hit
static inline int probe(S*s,u8 px,u8 py,u8 prevy){ u8 t=tile(s,px,py); if(!solid(t)||t==0xC0) return 0; u8 c;
  if(t<0xC0) c=(py&0xF8)-1; else { u8 k=t&15; if(t<0xD0||(t>=0xE0&&t<0xF0)) k-=9; else k-=1; c=(py&0xF8)+k; if(c>=py) return 0; }
  u8 a=prevy-s->y+py; if(a<=c){ s->y=c-7; return 1; } return 2; }
enum { I_N=0,I_R=1,I_L=2,I_U=4,I_D=8,I_J=16 };
static inline void jumpframe(S*s){ u8 prevy=s->y; phys(s); int b=0;
  if(s->x<0x16){ s->dxh=0; s->dxl=0x80; b=1; } else if(s->x>=0xEA){ s->dxh=0xff; s->dxl=0x80; b=1; }
  if(b){ if(s->far!=1){ u16 h=(u16)(s->t*16)-((s->vh<<8)|s->vl); s->vh=h>>8; s->vl=h; s->t=0; } phys(s); }
  u8 py=s->y+7,px=s->x-3; int r=probe(s,px,py,prevy); if(r==0) r=probe(s,px+7,py,prevy)?:0; 
  if(r==2){ if(s->dxh==0) s->x=((u8)(s->x-8)|7)+4; else s->x=(s->x|7)-4; s->apex=1; s->dxh=s->dxl=s->vh=s->vl=s->t=0; return; }
  if(r==1){ s->jmp=0; s->alive=s->far^1; s->land=4; s->apex=0; return; }
  if(s->apex==1){ if((u8)(s->y-0x0F)>=s->y0) s->far=1; }
  else if(s->t==0x14) s->apex=1; }
static inline void ladmove(S*s,int dy){ s->y+=dy; s->tog^=1; if(s->tog){ s->x=(s->x|3)&~4; s->onl=1; } else { u8 f=s->y+8; s->onl= !(f==s->lb||f==s->lt); } }
static inline void control(S*s,int in){
  if(s->jmp){ jumpframe(s); return; }
  if(s->land){ s->land--; return; }
  if(!s->onl){
    if(in&I_J){ s->jmp=1; if(in&I_R){s->dxh=0;s->dxl=0x80;} else if(in&I_L){s->dxh=0xff;s->dxl=0x80;} else s->dxh=s->dxl=0; s->vh=1; s->vl=0x48; s->t=s->xf=s->yf=0; s->y0=s->y; return; }
    int dir=0; if((in&I_R)&&s->x<0xEA) dir=1; else if((in&I_L)&&s->x>=0x16) dir=-1;
    if(dir){ if(s->mv){ s->x+=dir; s->mv--; } else s->mv=2; return; }
    u8 d=s->y+8,a=(s->x|3)&~4; int i,top=0; for(i=0;i<NLAD;i++) if(LX[i]==a){ if(LT[i]==d){top=1;break;} if(LB[i]==d) break; } 
    if(i==NLAD) return; s->lt=LT[i]; s->lb=LB[i];
    if(top){ if(!(in&I_D)) return; } else { if(!(in&I_U)) return; if(s->mv){s->mv--;return;} s->mv=4; ladmove(s,-2); return; }
  }
  if(in&I_D){ if(s->mv){s->mv--;return;} s->mv=3; ladmove(s,2); return; }
  if(in&I_U){ if(s->mv){s->mv--;return;} s->mv=4; ladmove(s,-2); return; } }
static inline void rivet(S*s){ if(s->x==0x4B||s->x==0xB3){ s->ind=1; return; } if(!s->ind) return; s->ind=0; u8 a=s->y-1; if(a>=0xD0) return;
  int b=0; if(a&0x80) b|=4; if(a&0x20) b|=2; if((a>>5)==6) b|=2; if(s->x&0x80) b|=1; s->mask&=~(1<<b); }
static inline void fall(S*s){ if(s->onl||s->jmp) return; u8 px=s->x-3,py=s->y+12; if(solid(tile(s,px,py))) return; if((px&7)&&solid(tile(s,px+8,py))) return;
  s->dxh=s->dxl=s->vh=s->vl=s->t=s->xf=s->yf=0; s->jmp=1; s->apex=1; s->y0=s->y; }
static inline int adiff(u8 a,u8 b){ int d=(int)a-b; return d<0?-d:d; }
static inline void squares(S*s){ if(use_squares&&adiff(s->y,0x50)<14&&(adiff(s->x,0x73)<12||adiff(s->x,0x8D)<12)) s->alive=0; }
// one play frame, returns 1 if the screen is completed on this frame
static inline int mstep(S*s,int in){ control(s,in); rivet(s); fall(s); squares(s); return s->mask==0; }
// drop variables that are overwritten before being read again
static inline void canon(S*s){ if(!s->jmp){ s->xf=s->yf=s->dxh=s->dxl=s->vh=s->vl=s->t=s->y0=s->apex=0; } if(!s->onl) s->lt=s->lb=0; }
static const S START={.x=0x3f,.y=0xf0,.mv=1,.ind=1,.mask=0xff,.alive=1};
#endif
