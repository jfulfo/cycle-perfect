// Exact movement model of play (state 4E04 == 3), including blue ghosts, eyes and the pause after a ghost is eaten: Pac-Man, ghosts, dots, house release, scatter/chase, fruit flag.
// Own C code written from the behaviour of the ROM; it uses the game's own RAM layout so that it can be compared with the emulator byte by byte.
#ifndef MODEL3_H
#define MODEL3_H
#include "pm.h"
typedef struct { u8 d[0x100]; u8 e[0x20]; u8 dots[32]; u8 tick,frz; /* 4C86 low digit (0.1 s = 6 frames); ticks left of the pause */ } G; // 4D00.., 4E00.., 4000-43FF
static int NOGH; static u8 COL[0x400]; static u8 WALLT[0x400]; static u8 KIND[0x400]; static short DOTI[0x400]; static short DOTA[244]; /* walls (tile & C0 == C0), dot kinds 10/14 at level start, dot index */ 
static void m3_init(M*m){ int n=0; memcpy(COL,m->mem+0x400,0x400); for(int a=0;a<0x400;a++){ u8 t=m->mem[a]; WALLT[a]=t; DOTI[a]=-1; if(a>=0x40&&a<0x3c0&&(t==0x10||t==0x14)){ KIND[a]=t; DOTA[n]=a; DOTI[a]=n++; WALLT[a]=0x40; } } if(n!=244) fprintf(stderr,"dots %d\n",n); }
                               // colour RAM of the maze (constant during play)
static const signed char VL[4]={0,1,0,-1}, VH[4]={-1,0,1,0};
enum { ALIVE=0, DEAD=1, EATEN=2 };
typedef struct { int task[2]; int en; int en_half; int fruit; int dot; int eat; } EV; // eat: ghost points index 1..4 (200..1600) // AI tasks of each half-step (bits), energizer eaten in half-step 1/2, fruit eaten
#define D(a) (g->d[(a)&0xff])
#define EE(a) (g->e[(a)&0x1f])
static void g_load(G*g,M*m){ memcpy(g->d,&MB(m,0x4D00),0x100); memcpy(g->e,&MB(m,0x4E00),0x20); memset(g->dots,0,32); for(int i=0;i<244;i++){ u8 t=m->mem[DOTA[i]]; if(t==0x10||t==0x14) g->dots[i>>3]|=1<<(i&7); } g->tick=MB(m,0x4C86)&15; g->frz=0; for(int a=0x4C90;a<0x4CC0;a+=3) if(MB(m,a)&&MB(m,a+1)==3) g->frz=MB(m,a)&0x3f; }
static inline int taddr(u8 l,u8 h){ return (0x40+((u8)(h-0x20)*32&0x3ff)+(u8)(l-0x20)); }
static inline u8 tl(G*g,u8 l,u8 h){ int a=taddr(l,h); return a<0x400?WALLT[a]:COL[a-0x400]; }
static inline int grot(G*g,int p){ u8*q=g->d+p; u32 v=(u32)(q[0]|q[1]<<8)<<16|(q[2]|q[3]<<8); int c=v>>31; v=v<<1|c; q[0]=v>>16; q[1]=v>>24; q[2]=v; q[3]=v>>8; return c; }
static const u8 PN[4]={0x56,0x62,0x6e,0x7a}, PT[4]={0x5e,0x6a,0x76,0x82};
static inline void setv(u8*p,int d){ p[0]=(u8)VL[d]; p[1]=(u8)VH[d]; }
static int choose_dir(G*g,u8 l,u8 h,u8 tl_,u8 th,int dir){ int back=dir^2,best=0xffff,b=dir; for(int k=0;k<4;k++){ if(k==back) continue; u8 l2=l+VL[k],h2=h+VH[k]; if((tl(g,l2,h2)&0xC0)==0xC0) continue; int a=l2>tl_?l2-tl_:tl_-l2,c=h2>th?h2-th:th-h2; int q=(a*a+c*c)&0xffff; if(best>=q){ best=q; b=k; } } return b; }
static int bluedir(G*g,u8 l,u8 h,int dir){ int back=dir^2; u16 r=D(0xc9)|D(0xca)<<8; r=r*5+1; r&=0x1fff; D(0xc9)=r; D(0xca)=r>>8; int k=ROM[r]&3; for(int i=0;i<4;i++){ if(k!=back&&(tl(g,l+VL[k],h+VH[k])&0xC0)!=0xC0) return k; k=(k+1)&3; } return k; }
#ifndef AIHOOK
#define AIHOOK(g,n,l,h,dir)
#endif
static void ai(G*g,int n){ u8 l=D(0x0a+2*n),h=D(0x0b+2*n); int dir=D(0x2c+n); AIHOOK(g,n,l,h,dir); u8 pl=D(0x39),ph=D(0x3a),a,b; int chase=(D(0xc1)&1)||EE(4)!=3; static const u8 SL[4]={0x1d,0x1d,0x40,0x40},SH[4]={0x22,0x39,0x20,0x3b};
  if(n==0&&D(0xb6)) chase=1;
  if(!chase){ a=SL[n]; b=SH[n]; } else if(n==0){ a=pl; b=ph; }
  else if(n==1){ u16 v=(u16)((D(0x1c)|D(0x1d)<<8)*4+(pl|ph<<8)); a=v; b=v>>8; }
  else if(n==2){ u16 v=(u16)((D(0x1c)|D(0x1d)<<8)*2+(pl|ph<<8)); a=(u8)(2*(v&255)-D(0x0a)); b=(u8)(2*(v>>8)-D(0x0b)); }
  else { int x=abs(pl-l),y=abs(ph-h); if(((x*x+y*y)&0xffff)<0x40){ a=SL[3]; b=SH[3]; } else { a=pl; b=ph; } }
  int k=choose_dir(g,l,h,a,b,dir); D(0x2c+n)=k; setv(g->d+0x1e +2*n,k); }
static void gmove(G*g,int n,EV*ev,int half);
static void ghost(G*g,int n,EV*ev,int half){ if(n==0?!D(0xa0):D(0xa0+n)!=1) return; if(D(0xac+n)) return; u8*p=g->d+2*n; // p[0],p[1] position; +0a next tile; +14 vector; +1e next vector
  if(n==0&&D(0xa3)){ u8 left=0xf4-EE(0x0e); if(!D(0xb6)&&D(0xbb)>=left) D(0xb6)=1; if(!D(0xb7)&&D(0xbc)>=left) D(0xb7)=1; }
  { int a=taddr(p[0x31],p[0x32]); D(0x99+n)=a<0x400&&COL[a]==0x1b; }
  int pt=D(0x99+n)?PT[n]:D(0xa7+n)?PN[n]+4:n==0&&D(0xb7)?0x4e:n==0&&D(0xb6)?0x52:PN[n]; if(!grot(g,pt)) return; gmove(g,n,ev,half); }
static void gmove(G*g,int n,EV*ev,int half){ u8*p=g->d+2*n;
  if(((p[0x14]?p[0]:p[1])&7)==4){ int skip=0; u8*nh=p+0x0b; if(*nh==0x1d){ *nh=0x3d; skip=1; } else if(*nh==0x3e){ *nh=0x1e; skip=1; } else if(*nh<0x21||*nh>=0x3b) skip=1;
    if(!skip){ int a=taddr(p[0x0a],*nh); if(D(0xa7+n)) ev->task[half]|=0x10<<n; else if(!(a<0x400&&COL[a]==0x1a)) ev->task[half]|=1<<n; }
    if(D(0xb1+n)){ D(0xb1+n)=0; int k=D(0x28+n)^2; D(0x2c+n)=k; setv(p+0x1e,k); }
    p[0x0a]+=p[0x1e]; p[0x0b]+=p[0x1f]; p[0x14]=p[0x1e]; p[0x15]=p[0x1f]; D(0x28+n)=D(0x2c+n); }
  p[0]+=p[0x14]; p[1]+=p[0x15]; p[0x31]=(p[0]>>3)+0x20; p[0x32]=(p[1]>>3)+0x1e; }
static inline int wallahead(G*g,u8*v){ return (tl(g,D(0x39)+v[0],D(0x3a)+v[1])&0xC0)==0xC0; }
static void pac(G*g,int joy,EV*ev,int half){ if(D(0x9d)!=0xff){ D(0x9d)--; return; } if(!grot(g,D(0xa6)?0x4a:0x46)) return; D(0x9e)=EE(0x0e);
  u8*cur=g->d+0x1c,*nx=g->d+0x26; u8 h=D(0x3a);
  if(h<0x21||h>=0x3b){ D(0xbf)=1; if(joy&J_L){ D(0x30)=2; setv(cur,2); } else if(joy&J_R){ D(0x30)=0; setv(cur,0); } }
  else { int k=joy&J_L?2:joy&J_R?0:joy&J_U?3:joy&J_D?1:-1; int use=0; if(k>=0){ D(0x3c)=k; setv(nx,k); } else { nx[0]=cur[0]; nx[1]=cur[1]; }
    if(wallahead(g,nx)){ if(k<0){ if(((D(0x30)&1?D(8):D(9))&7)==4) return; use=1; D(0x30)=D(0x3c); } else { if(wallahead(g,cur)&&((D(0x30)&1?D(8):D(9))&7)==4) return; } } else use=1;
    if(use){ cur[0]=nx[0]; cur[1]=nx[1]; if(k>=0||0) D(0x30)=D(0x3c); } }
  u8 l=D(8)+cur[0]; h=D(9)+cur[1]; if(D(0x30)&1){ int q=h&7; if(q<4) h++; else if(q>4) h--; } else { int q=l&7; if(q<4) l++; else if(q>4) l--; }
  D(8)=l; D(9)=h; D(0x39)=(l>>3)+0x20; D(0x3a)=(h>>3)+0x1e; { int w=D(0xbf); D(0xbf)=0; if(w) return; }
  if(D(0xd2)&&D(0xd4)&&l==0x94&&h==0x80){ ev->fruit=1; D(0xd2)=D(0xd3)=0; }
  D(0x9d)=0xff; int a=taddr(D(0x39),D(0x3a)); int di=a<0x400?DOTI[a]:-1; if(di<0||!(g->dots[di>>3]>>(di&7)&1)) return; u8 c=KIND[a];
  EE(0x0e)++; g->dots[di>>3]&=~(1<<(di&7)); ev->dot=1; D(0x9d)=c==0x10?1:6; if(EE(0x12)) D(0x9f)++; else if(!D(0xa3)){ if(D(0xa2)) EE(0x11)++; else if(D(0xa1)) EE(0x10)++; else EE(0x0f)++; }
  if(c==0x14){ ev->en=1; ev->en_half=half; D(0xcb)=D(0xbd); D(0xcc)=D(0xbe); D(0xa6)=1; for(int i=0;i<4;i++) D(0xa7+i)=D(0xb1+i)=1; D(0xb5)=1; D(0xc8)=0; D(0xd0)=0; } }
static void revive(G*g,int n,u8 l,u8 h){ D(0x0a+2*n)=D(0x31+2*n)=l; D(0x0b+2*n)=D(0x32+2*n)=h; D(0xa0+n)=D(0xac+n)=D(0xa7+n)=0; }
static void eyes(G*g,EV*ev,int hf){ if(D(0xab)){ D(0xac+D(0xab)-1)=1; D(0xab)=0; }
  for(int n=0;n<4;n++){ int s=D(0xac+n); u8*p=g->d+2*n; if(!s) continue; if(s==1){ gmove(g,n,ev,hf); if(p[0]==0x64&&p[1]==0x80) D(0xac+n)=2; }
    else if(s==2){ p[0]++; D(0x28+n)=D(0x2c+n)=1; if(p[0]==0x80){ if(n<2) revive(g,n,0x2f,0x2e); else D(0xac+n)=3; } }
    else { int k=n==2?2:0; p[1]+=VH[k]; D(0x28+n)=D(0x2c+n)=k; if(p[1]==(n==2?0x90:0x70)){ revive(g,n,0x2f,n==2?0x30:0x2c); D(0x28+n)=D(0x2c+n)=1; } } } }
static int half(G*g,int joy,EV*ev,int hf){ eyes(g,ev,hf);
  if(D(0xa4)){ if(D(0xd1)==0){ D(0xd1)=1; g->frz=10; } else if(D(0xd1)==2){ D(0xab)=D(0xa4); D(0xa4)=0; D(0xd1)=0; } return ALIVE; }
  if(!NOGH){ int b=0; for(int n=3;n>=0&&!b;n--) if(!D(0xac+n)&&D(0x31+2*n)==D(0x39)&&D(0x32+2*n)==D(0x3a)) b=n+1;
    if(!b&&D(0xa6)) for(int n=3;n>=0&&!b;n--) if(!D(0xac+n)&&(u8)(D(2*n)-D(8))<4&&(u8)(D(2*n+1)-D(9))<4) b=n+1;
    if(b){ D(0xa4)=b; if(!D(0xa7+b-1)){ D(0xa5)=b; return DEAD; } D(0xa5)=0; ev->eat=++D(0xd0); return ALIVE; } D(0xa5)=0; }
  pac(g,joy,ev,hf); for(int n=0;n<4;n++) ghost(g,n,ev,hf);
  if(D(0xa6)){ int e=0; if(D(0xa7)|D(0xa8)|D(0xa9)|D(0xaa)){ u16 z=(D(0xcb)|D(0xcc)<<8)-1; D(0xcb)=z; D(0xcc)=z>>8; e=!z; } else e=1; if(e){ for(int n=0;n<4;n++) if(!D(0xac+n)) D(0xa7+n)=0; D(0xcb)=D(0xcc)=0; D(0xa6)=D(0xc8)=D(0xd0)=0; } }
  if(!D(0xa1)){ if(EE(0x12)?D(0x9f)==7:EE(0x0f)>=D(0xb8)) D(0xa1)=2; }
  if(!D(0xa2)){ if(EE(0x12)?D(0x9f)==0x11:EE(0x10)>=D(0xb9)) D(0xa2)=3; }
  if(!D(0xa3)){ if(EE(0x12)){ if(D(0x9f)==0x20) EE(0x12)=0,D(0x9f)=0; } else if(EE(0x11)>=D(0xba)) D(0xa3)=3; }
  return ALIVE; }
static void leavehouse(G*g){ if(D(0xa4)) return; u8 c=D(0x94)>>7; D(0x94)=D(0x94)<<1|c; if(!c) return;
  for(int n=0;n<4;n++){ u8*p=g->d+2*n; int s=D(0xa0+n); if(s==1) continue; if(n==0){ if(s) continue; s=2; }
    if(s==0){ if(p[0]==0x78||p[0]==0x80){ int k=D(0x28+n)^2; D(0x2c+n)=k; setv(p+0x1e,k); } D(0x28+n)=D(0x2c+n); p[0]+=p[0x1e]; p[1]+=p[0x1f]; }
    else if(s==3){ int k=n==2?0:2; p[1]+=VH[k]; D(0x28+n)=D(0x2c+n)=k; if(p[1]==0x80) D(0xa0+n)=2; }
    else { p[0]--; D(0x28+n)=D(0x2c+n)=3; if(p[0]==0x64){ p[0x0a]=0x2c; p[0x0b]=0x2e; p[0x14]=0; p[0x15]=1; p[0x1e]=0; p[0x1f]=1; D(0x28+n)=D(0x2c+n)=2; D(0xa0+n)=1; } } } }
static int gframe(G*g,int joy,EV*ev){ memset(ev,0,sizeof *ev); if(++g->tick==6){ g->tick=0; if(g->frz&&!--g->frz) D(0xd1)++; } int r=half(g,joy,ev,0); if(r) return r; r=half(g,joy,ev,1); if(r) return r;
  { u16 z=D(0x97)|D(0x98)<<8; if(D(0x9e)!=EE(0x0e)) z=0; else { z++; if(z==(D(0x95)|D(0x96)<<8)){ z=0; if(!D(0xa1)) D(0xa1)=2; else if(!D(0xa2)) D(0xa2)=3; else if(!D(0xa3)) D(0xa3)=3; } } D(0x97)=z; D(0x98)=z>>8; }
  leavehouse(g); if(++D(0xc4)==8){ D(0xc4)=0; D(0xc0)^=1; }
  if(!D(0xa6)&&D(0xc1)!=7){ u16 z=(D(0xc2)|D(0xc3)<<8)+1; D(0xc2)=z; D(0xc3)=z>>8; int k=2*D(0xc1); if(z==(D(0x86+k)|D(0x87+k)<<8)){ D(0xc1)++; for(int n=0;n<4;n++) D(0xb1+n)=1; } }
  if(!D(0xd4)&&((EE(0x0e)==70&&!EE(0x0c))||(EE(0x0e)==170&&!EE(0x0d)))){ EE(EE(0x0e)==70?0x0c:0x0d)=1; D(0xd2)=0x94; D(0xd3)=0x80; D(0xd4)=1; }
  for(int hf=0;hf<2;hf++) for(int n=0;n<4;n++) { if(ev->task[hf]>>n&1) ai(g,n); if(ev->task[hf]>>n&0x10){ u8 l=D(0x0a+2*n),h=D(0x0b+2*n); int k=D(0xac+n)?choose_dir(g,l,h,0x2c,0x2e,D(0x2c+n)):bluedir(g,l,h,D(0x2c+n)); D(0x2c+n)=k; setv(g->d+0x1e +2*n,k); } }
  return ALIVE; }
#undef D
#undef EE
#endif
