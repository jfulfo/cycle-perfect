/* Per-frame model of Barnstorming's game logic (game mode 1 only), plus collision tables that are
   extracted from the emulator. Game tables are read from the ROM at run time. */
#ifndef MODEL_H
#define MODEL_H
#include "emu.h"
typedef struct {
  uint8_t f,y,vy,vx,dx,dy,fx,fy;      /* frame counter, height, vertical/horizontal speed, moves, fractions */
  uint8_t x0,xb,type,idx;             /* object x (E8), wide object x (DF), F3, map index */
  uint8_t hit[4],tmr[4];              /* B1.., AC.. */
  uint8_t kst,fallT,cd,left,fin,on;   /* AA, AB, D2, D3, B0, CF */
  uint8_t gf,gi,gx[4],gc[4],gn[4],gt[4],ga[4]; /* D0, A5, E8+X, E0+X low nibble, C2+X, C5+X, ED+X */
  uint8_t dc,f1,f2,pa,wa,start;       /* DC, F1, F2, 90, 91, A8==0 flag unused */
  uint8_t js;                         /* joystick nibble used this frame */
} S;
extern uint8_t TW[106][160][3][3], TB[106][184][3], TG[3][106][162][2][3][3]; /* windmill, barn, geese */
static inline void m_disp(S*s){ /* effect of the display kernel: collision latches, goose/plane animation, falling */
  /* collisions use positions produced by the logic of this frame */
  int y=s->y-20;
  if(s->type){ if(s->xb<184&&TB[y][s->xb][s->pa])s->hit[0]=1; }
  else if(s->x0<160&&s->idx&&(ROM[0xC00+s->idx])==3){ if(TW[y][s->x0][s->pa][s->wa])s->hit[0]=1; }
  for(int k=1;k<4;k++) if(TG[k-1][y][s->gx[k]][s->gc[k]?1:0][s->ga[k]>>4][s->pa]) s->hit[k]=1;
  if(!(s->f&7)){ s->dc=(s->dc+1)&7; s->f1=ROM[0xEBA+s->dc]; }
  s->f2=(s->f&1)?0:0x20;
  if(!s->fallT&&s->vx<10&&s->y<0x7D)s->y++;
  s->f++;
}
static inline void m_logic(S*s,int in){
  int js=((in&IU)?0:1)|((in&ID)?0:2); if(s->tmr[0])js=0; s->js=js;
  int btn=!!(in&IB);
  if(!s->on){ if(!btn)return; s->on=1; s->f=1; }
  if(!s->fin){
    if(!(s->f&1)){
      if(btn){ if(s->vx<37)s->vx++; else s->vx=37; }
      else { if(s->vx<24)s->vx++; else if(s->vx>24)s->vx--; }
      int v=0; if(js!=3){v=s->vy+5; if(v>23)v=23;} s->vy=v;
    }
  }
  /* geese */
  { uint8_t fl=s->gf;
    for(int k=3;k>=1;k--,fl>>=1){
      if(!(fl&1))continue;
      int p=s->gx[k]?s->gx[k]:0xA0; int n=(p-(uint8_t)(s->dx-1))&255;
      if(n&&n<0xA1){
        s->gc[k]=0; if(n<ROM[0xD06+s->gt[k]])s->gc[k]=s->gt[k];
        s->gx[k]=n;
      } else if(s->gc[k]){ s->gx[k]=ROM[0xD01+s->gc[k]]; s->gc[k]=0; s->gt[k]=0; }
      else { s->gn[k]=(s->gn[k]+1)&3; s->gt[k]=ROM[0xD00+ROM[0xCEC]+s->gn[k]]; s->gf^=ROM[0xCF0+k]; s->gx[k]=0; }
    }
  }
  /* animation */
  if(!(s->f&1)&&(btn||!(s->f&3)))s->pa++;
  if(s->pa>=3)s->pa=0;
  if(!(s->f&3))s->wa++;
  if(s->wa>=3)s->wa=0;
  if(s->fallT)s->fallT--;
  if(s->cd)s->cd--;
  for(int k=1;k<4;k++)s->ga[k]=s->f1;
  int cur=ROM[0xC00+s->idx];
  int knock=0;
  if(s->tmr[0]){s->tmr[0]--;knock=1;}
  else {
    s->kst=0xFF;
    if(s->hit[0]){
      if(cur&1)knock=2;
      else {
        if(s->xb>=0x0C){int th=(in&ILA)?0x79:0x64; if(s->y<th)knock=2;}
        if(!knock&&!s->cd){ s->cd=0x50; if(s->xb>=0x30&&s->left){ /* BCD */ s->left=(s->left&15)?s->left-1:s->left-7; if(!s->left)s->fin=1; } }
      }
      if(knock){s->fallT=0x46;s->tmr[0]=0x23;}
    }
  }
  if(knock){
    s->hit[0]=0;
    if(!(s->kst&0x80)){
      int y=s->y;
      if(s->kst==1){ if(s->f&1)y+=5; else {y=(uint8_t)(y+5-6); if(y<0x64)y+=2;} }
      else { if(s->f&1)y+=4; else y=(uint8_t)(y+4-9); }
      s->y=y;
    }
    int k=s->kst;
    if(k&0x80){ if(cur&1)k=s->x0<0x20?0:2; else k=s->xb>=0x39?2:(s->y<0x5A?0:1); }
    if(k==2){s->vx=0;s->dx=0xFF;s->kst=2;} else {s->kst=k;s->dx=1;s->vx=4;}
  }
  for(int k=3;k>=1;k--){
    if(s->tmr[k]){ s->tmr[k]--; if(s->gx[k]){s->gx[k]+=2;s->ga[k]=s->f2;s->hit[k]=0;} }
    else if(s->hit[k]){ s->vx=0x10; s->tmr[k]=0x30; }
  }
  if(!s->tmr[0]){ int v=s->vx; if(js!=3)v-=v>>4; s->dx=v>>4; int q=(v&15)+s->fx; if(q>=16)s->dx++; s->fx=q&15; }
  { int v=s->vy; s->dy=v>>4; int q=(v&15)+s->fy; if(q>=16)s->dy++; s->fy=q&15; }
  if(!s->fin){
    int y=s->y; if(!(js&2))y+=s->dy; if(!(js&1))y-=s->dy; y&=255;
    if(y<0x14)y=0x14; if(y>=0x7E)y=0x7D; s->y=y;
  }
  int spawn=0;
  if(s->type){
    int n=(s->xb-s->dx)&255; if(n>=0xF0){n=0;s->x0=0;spawn=1;} s->xb=n; /* reaching exactly 0 does not spawn: needs a borrow */
  } else { int n=(s->x0-s->dx)&255; if(n>=0xF0){n=0;spawn=2;} s->x0=n; }
  int wide=0;
  if(spawn){
    s->hit[0]=0; s->idx=(s->idx+1)&0x3F; int t=ROM[0xC00+s->idx];
    if(t==0||(t&1)){s->type=0;s->x0=0x9F;}
    else {s->type=t>>1;s->xb=0xB7;wide=1;}
  } else if(s->type)wide=1;
  if(wide){int n=(s->xb-0x18)&255; if(n>=0xE0)n=(n-0x60)&255; s->x0=n;}
  if(s->vx>=0x20){
    int mk=(in&IRA)?0x1F:0x3F; if(!(s->f&mk))s->gi++;
    s->gi&=15; s->gf|=ROM[0xD00+ROM[0xCE8]+s->gi];
  }
}
static inline void m_frame(S*s,int in){ m_logic(s,in); m_disp(s); }
/* state right after the frame in which Reset was pressed */
static void m_init(S*s){memset(s,0,sizeof *s);s->y=0x7D;s->left=0x10;s->gn[1]=s->gn[2]=s->gn[3]=1;s->kst=0;}
static void topc(M*m,int pc){do step(m);while((m->PC|0xE000)!=pc);}
static void tables(const char*cache){
  FILE*f=fopen(cache,"rb");
  if(f){if(fread(TW,sizeof TW,1,f)==1&&fread(TB,sizeof TB,1,f)==1&&fread(TG,sizeof TG,1,f)==1){fclose(f);return;}fclose(f);}
  M b;power(&b);frame(&b,IRES);frame(&b,0);for(int i=0;i<70;i++)frame(&b,IB);topc(&b,0xF01B);
  for(int i=0;i<4;i++)R(&b,0xB1+i)=0; R(&b,0xD0)=0;
  for(int i=1;i<4;i++){R(&b,0xE8+i)=0;R(&b,0xE0+i)=0;}
  for(int y=0;y<106;y++)for(int a=0;a<3;a++){
    R(&b,0x8F)=y+20;R(&b,0x9A)=ROM[0xE78+a];
    for(int x=0;x<160;x++)for(int w=0;w<3;w++){M m=b;R(&m,0xA6)=ROM[0xED7+w];R(&m,0xF4)=0xFF;R(&m,0xF3)=0;R(&m,0xE8)=x;tosync(&m);TW[y][x][a][w]=R(&m,0xB1)>>7;}
    for(int x=0;x<184;x++){M m=b;R(&m,0xF3)=1;R(&m,0xDF)=x;int k=x>=0xA0?(x-0xA0)>>2:x>=0x18?6:(x>>2)+7;R(&m,0xF4)=x<0x18?0:0xFF;
      R(&m,0xA2)=0xFF&ROM[0xCF4+k];R(&m,0xA3)=0xFE&ROM[0xCF4+k];int e=(x-0x18)&255;if(e>=0xE0)e=(e-0x60)&255;R(&m,0xE8)=e;tosync(&m);TB[y][x][a]=R(&m,0xB1)>>7;}
    for(int x=0;x<162;x++)for(int c=0;c<2;c++)for(int g=0;g<3;g++){M m=b;R(&m,0xF4)=0;R(&m,0xF3)=0;R(&m,0xE8)=0x9F;
      for(int k=1;k<4;k++){R(&m,0xE8+k)=x;R(&m,0xE0+k)=c?4:0;R(&m,0xED+k)=g*16;}
      topc(&m,0xF308);for(int k=1;k<4;k++)TG[k-1][y][x][c][g][a]=R(&m,0xB1+k)>>7;}
  }
  f=fopen(cache,"wb");fwrite(TW,sizeof TW,1,f);fwrite(TB,sizeof TB,1,f);fwrite(TG,sizeof TG,1,f);fclose(f);
}
static int m_cmp(S*s,M*m,int verbose){
  int bad=0;
#define C(name,v,a) if((uint8_t)(v)!=R(m,a)){bad++;if(verbose)printf("  %s model %02X emu %02X\n",name,(uint8_t)(v),R(m,a));}
  C("f",s->f,0x81)C("y",s->y,0x8F)C("vy",s->vy,0xD5)C("vx",s->vx,0xD6)C("dx",s->dx,0xD8)C("dy",s->dy,0xD7)C("fx",s->fx,0xDA)C("fy",s->fy,0xD9)
  C("x0",s->x0,0xE8)C("xb",s->xb,0xDF)C("type",s->type,0xF3)C("idx",s->idx,0xA4)
  for(int k=0;k<4;k++){if(s->hit[k]!=R(m,0xB1+k)>>7){bad++;if(verbose)printf("  hit%d model %d emu %d\n",k,s->hit[k],R(m,0xB1+k)>>7);}C("tmr",s->tmr[k],0xAC+k)}
  C("kst",s->kst,0xAA)C("fallT",s->fallT,0xAB)C("cd",s->cd,0xD2)C("left",s->left,0xD3)
  C("gf",s->gf,0xD0)C("gi",s->gi,0xA5)
  for(int k=1;k<4;k++){C("gx",s->gx[k],0xE8+k)if(s->gc[k]!=(R(m,0xE0+k)&15)){bad++;if(verbose)printf("  gc%d model %02X emu %02X\n",k,s->gc[k],R(m,0xE0+k));}
   C("gn",s->gn[k],0xC2+k)C("gt",s->gt[k],0xC5+k)C("ga",s->ga[k],0xED+k)}
  C("dc",s->dc,0xDC)C("f1",s->f1,0xF1)C("f2",s->f2,0xF2)C("pa",s->pa,0x90)C("wa",s->wa,0x91)
  return bad;
}
#endif
