// A frame-level model of one-player Tetris play, used only to PREDICT. The emulator is the judge.
#pragma once
#include "nes.hpp"
#include <vector>
#include <array>
#include <atomic>
#include <algorithm>
#include <cmath>
enum { bA=0x80,bB=0x40,bSel=0x20,bStart=0x10,bU=8,bD=4,bL=2,bR=1 };
static const u8 SPAWN[7]={2,7,8,10,11,14,18}; // T J Z O S L I in their spawn orientation
static u8 TYPEOF[19]; static i8 CX[19][4],CY[19][4]; static u8 ROTB[19],ROTA[19];
static u16 SEQ[32767]; static int IDX[65536];
static inline u16 lfsr(u16 s){ return (((s>>9)^(s>>1))&1)<<15|s>>1; }
static void game_init(){
  // piece shapes are read out of the user's ROM: 3 bytes per square (y, tile, x), 4 squares per orientation
  const u8*o=PRG+0x0A9C; for(int i=0;i<19;i++) for(int k=0;k<4;k++){ CY[i][k]=(i8)o[i*12+k*3]; CX[i][k]=(i8)o[i*12+k*3+2]; }
  memcpy(TYPEOF,PRG+0x193B,19); // the piece of each orientation, and below the pictures per row of each level: also read out of the ROM
  auto cyc=[&](std::vector<int> v){ int n=v.size(); for(int i=0;i<n;i++){ ROTA[v[i]]=v[(i+1)%n]; ROTB[v[i]]=v[(i+n-1)%n]; } };
  cyc({0,1,2,3}); cyc({4,5,6,7}); cyc({8,9}); cyc({10}); cyc({11,12}); cyc({13,14,15,16}); cyc({17,18});
  for(int i=0;i<65536;i++) IDX[i]=-1; u16 s=0x8988; for(int i=0;i<40;i++) s=lfsr(s); for(int i=0;i<32767;i++){ SEQ[i]=s; IDX[s]=i; s=lfsr(s); } if(s!=SEQ[0]) { fprintf(stderr,"rng period is not 32767\n"); exit(1); }
}
struct Board { u16 r[20]; // bit x = column x filled
  bool operator==(const Board&o)const{ return !memcmp(r,o.r,40); } };
static inline bool valid(const Board&b,int o,int x,int y){ if(o==10&&0) return 0; for(int k=0;k<4;k++){ int cy=y+CY[o][k],cx=x+CX[o][k]; if(cy<-2||cy>=20||cx<0||cx>=10) return false; if(cy>=0&&(b.r[cy]>>cx&1)) return false; } return true; }
static Board board_of(const u8*ram){ Board b; for(int y=0;y<20;y++){ b.r[y]=0; for(int x=0;x<10;x++) if(ram[0x400+y*10+x]!=0xEF) b.r[y]|=1<<x; } return b; }
static int place(Board&b,int o,int x,int y,int&cells){ int n=0; cells=0; for(int k=0;k<4;k++){ int cy=y+CY[o][k]; if(cy>=0) b.r[cy]|=1<<(x+CX[o][k]); }
  for(int q=y-2;q<=y+1;q++) if(q>=0&&b.r[q]==0x3FF){ for(int k=0;k<4;k++) if(y+CY[o][k]==q) cells++; for(int z=q;z>0;z--) b.r[z]=b.r[z-1]; b.r[0]=0; n++; } return n; }
struct Pick { u8 next; bool reroll; };
struct GS { // what matters at the frame boundary after a spawn
  Board b; u8 cur,next,cnt,id; int ri; u16 fc; u8 lv; u8 held; u8 lo,hi; };
static inline Pick pick(int&ri,u8&cnt,u8&id){ cnt++; u8 s0=SEQ[ri]>>8; int i=(s0+cnt)&7; if(i!=7&&SPAWN[i]!=id){ id=SPAWN[i]; return {id,false}; }
  ri++; if(ri>=32767) ri-=32767; s0=SEQ[ri]>>8; i=((s0&7)+id)%7; id=SPAWN[i]; return {id,true}; }
static GS gs_of(const u8*m){ GS g; g.b=board_of(m); g.cur=m[0x62]; g.next=m[0xBF]; g.cnt=m[0x1A]; g.id=m[0x19]; g.ri=IDX[m[0x17]<<8|m[0x18]]; g.fc=m[0xB1]|m[0xB2]<<8; g.lv=m[0x64]; g.held=m[0xF7]; g.lo=m[0x70]; g.hi=m[0x71]; return g; }
static inline void line1(GS&g){ g.lo++; if((g.lo&15)>=10){ g.lo+=6; if(g.lo>=0xA0){ g.lo&=15; g.hi++; } } if(!(g.lo&15)){ u8 G=(g.hi<<4)|(g.lo>>4); if((u8)(g.lv-G)&0x80) g.lv++; } }
static int gravity(int lv){ return lv>=29?1:PRG[0x098E + lv]; }
// frames from spawn boundary to the next spawn, given the landing frame L and row Y, for `lines` rows cleared; fc is the counter at the spawn boundary
static int spawn_after(int L,int Y,int lines,u16 fc,int*atscore=0){ int r=Y-2<0?0:Y-2; int q=(20-r+3)/4; int C=L+q+q+3; if(!lines){ if(atscore)*atscore=C+1; return C+5; } int j=C+1; int n=0; for(;;j++) if(((fc+j-1)&3)==0&&++n==5) break; if(atscore)*atscore=j; return j+5; }
struct Move { u8 o; i8 x; i8 y; u8 lines; u8 cells; u8 L; u8 S; u8 delay; u8 hold; };  // S: frames to the next spawn
// The button plan for a target: turns and sideways taps on every other frame, then (slow levels) wait `delay` frames and hold Down.
struct Path { u8 in[250]; int n; int o,x,y; bool ok; int last; };
// at one row per frame, holding Down to the landing changes no movement but scores drop points; aim for 3 (at least 2)
static bool add_hold(Path&P){ int a=std::max(P.last+1,P.n-7); if(P.n-a<4) return false; for(int j=a;j<=P.n;j++) P.in[j-1]=bD; return true; }
// Up does nothing in play, but the falling code takes a different time: a harmless timing control in the last falling frames
static bool add_up(Path&P,int u){ for(int k=0;k<3;k++) if(u>>k&1){ int j=P.n-1-k; if(j<=P.last||P.in[j]) return false; P.in[j]=bU; } return true; }
static void run_path(const GS&g,int to,int tx,int delay,Path&P){
  int o=g.cur,x=5,y=0,grav=gravity(g.lv),ft=0,ary=0; u8 prev=g.held; P.ok=false; P.n=0; P.last=0; int wait=delay; bool down=false; bool soft=grav>1;
  for(int j=1;j<250;j++){
    u8 in=0; bool aligned=(o==to&&x==tx);
    if(!aligned){
      if(x!=tx){ u8 d=tx>x?bR:bL; if(!(prev&(bL|bR))) in|=d; }
      if(o!=to){ if(ROTA[o]==to){ if(!(prev&bA)) in|=bA; } else if(ROTB[o]==to){ if(!(prev&bB)) in|=bB; } else if(!(prev&bA)) in|=bA; } }
    else if(soft&&!(prev&(bL|bR))){ if(wait>0) wait--; else down=true; }
    if(down) in=bD;
    P.in[P.n++]=in; if(in) P.last=j; u8 nw=in&~prev; prev=in; ft++;
    // shift
    if(!(in&bD)&&(nw&(bL|bR))){ int nx=x+((in&bR)?1:-1); if(valid(g.b,o,nx,y)) x=nx; }
    // rotate
    if(nw&bA){ if(valid(g.b,ROTA[o],x,y)) o=ROTA[o]; } else if(nw&bB){ if(valid(g.b,ROTB[o],x,y)) o=ROTB[o]; }
    // drop
    bool drop=false; if(ary){ if((in&15)==bD){ if(++ary>=3){ ary=1; drop=true; } } else ary=0; } else if(!(in&3)&&(nw&15)==bD) ary=1;
    if(!drop&&ft>=grav) drop=true;
    if(drop){ ft=0; if(valid(g.b,o,x,y+1)) y++; else { P.o=o;P.x=x;P.y=y; P.ok=(o==to&&x==tx); return; } }
  }
}
struct Ev { double w[8]; };
static inline int pop10(unsigned v){ return __builtin_popcount(v); }
static double eval_board(const Board&b){ // smaller is worse; Dellacherie-style features
  int rt=0,ct=0,holes=0,wells=0,maxh=0; unsigned prev=0; int hd=0; unsigned cover=0;
  int top=20; for(int y=0;y<20;y++) if(b.r[y]){ top=y; break; }
  maxh=20-top;
  for(int y=top;y<20;y++){ unsigned r=b.r[y]; unsigned e=(r<<1)|0x801; rt+=pop10((e^(e>>1))&0x7FF); ct+=pop10((r^prev)&0x3FF); holes+=pop10(cover&~r&0x3FF); if(cover&~r&0x3FF) hd++; cover|=r; prev=r;
    }
  ct+=pop10(~prev&0x3FF);
  for(int x=0;x<10;x++){ int d=0; for(int y=top;y<20;y++){ unsigned e=(b.r[y]<<1)|0x801; if(!(e>>(x+1)&1)&&(e>>x&1)&&(e>>(x+2)&1)){ d++; wells+=d; } else d=0; } }
  double s=-3.2*rt-9.3*ct-7.9*holes-3.4*wells-2.0*hd; s-= maxh>6? (maxh-6)*(maxh-6)*3.0:0; s-=maxh*1.0; return s; }
