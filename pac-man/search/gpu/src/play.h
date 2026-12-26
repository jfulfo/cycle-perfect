// Pac-Man's movement model (the behaviour of model2.h) with the state in named variables instead of the game's RAM layout, for many copies on a graphics card.
// Compiled twice: by NVRTC for the card and by g++ for tests. Checked against the unchanged model2.h by modeltest.cpp: all bytes of the state.
#pragma once
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned int u32; typedef unsigned long long u64;
#define INL __forceinline__
#ifndef __CUDACC__
#undef INL
#define INL inline __attribute__((always_inline))
#endif
// the same for all copies of a launch: maze and level numbers
struct Tab { u8 nb[128*128];   // for tile (l,h) at h*128+l: bit k: wall in direction k; 0x10 no-choice tile, 0x20 tunnel tile; 0x40 dot, 0x80 energizer (at the start of the level)
  u8 rom[0x2000];              // the game's first 8 KB: its random directions are read from there
  u16 times[8]; u16 idle; u16 blue; u8 rel[3], elroy[2]; u8 play; };
struct Gh { int x,y,l,h,nl,nh,v,w,dir,nd,st,blue,eye,rev,tun; u32 pn,pt,pb; }; // v, w: directions of the present and the next step
struct S { Gh g[4]; int px,py,pl,ph,pv,pw,pd,p3c,bf,c9d,c9e,a4,a5,a6,ab,b5,b6,b7,c0,c1,c2,c4,c8,r,cb,d0,d1,fruit,d3,d4,idle,house,gd,tick,frz,ft; int dots,e0c,e0d,e0f,e10,e11,e12; u32 pat,patb,el1,el2; u32 dot[32]; int stk,tn,wm; u32 cl; }; // last four: only for the rule for a person, see hstep()
struct Ev { int t0,t1,en,half,fruit,dot,eat; int ways,mv,pm,wall; };  // mv: pixel steps of ghosts in this frame, pm: of Pac-Man, wall: frames halves in which he stood against a wall; ways: for each ghost (2 bits) the number of ways out of its last choice in this frame
enum { ALIVE_=0, DEAD_=1 };
INL int vl(int k){ return (k&1)?(k==1?1:-1):0; } INL int vh(int k){ return (k&1)?0:(k==0?-1:1); }
INL int add8(int a,int b){ return (a+b)&255; }
INL int tix(int l,int h){ return (h&127)*128+(l&127); }
INL int taddr_(int l,int h){ return 0x40+((h-0x20)*32&0x3ff)+((l-0x20)&255); }
INL int rol(u32&v){ int c=v>>31; v=v<<1|c; return c; }
INL int hasdot(const S&s,int a){ return a<0x400&&(s.dot[a>>5]>>(a&31)&1); }
INL int sq(int a){ return a*a; }
INL int choose(int nb,int l,int h,int tl,int th,int dir){ int best=0xffff,b=dir; for(int k=0;k<4;k++){ if(k==(dir^2)||(nb>>k&1)) continue; int q=(sq(add8(l,vl(k))-tl)+sq(add8(h,vh(k))-th))&0xffff; if(best>=q){ best=q; b=k; } } return b; }
template<int n> INL void gmove(S&s,const Tab*T,int*task){ Gh&g=s.g[n];
  if((((g.v&1)?g.x:g.y)&7)==4){ int skip=0; if(g.nh==0x1d){ g.nh=0x3d; skip=1; } else if(g.nh==0x3e){ g.nh=0x1e; skip=1; } else if(g.nh<0x21||g.nh>=0x3b) skip=1;
    if(!skip){ if(g.blue) *task|=0x10<<n; else if(!(T->nb[tix(g.nl,g.nh)]&0x10)) *task|=1<<n; }
    if(g.rev){ g.rev=0; g.nd=g.w=g.dir^2; }
    g.nl=add8(g.nl,vl(g.w)); g.nh=add8(g.nh,vh(g.w)); g.v=g.w; g.dir=g.nd; }
  g.x=add8(g.x,vl(g.v)); g.y=add8(g.y,vh(g.v)); g.l=(g.x>>3)+0x20; g.h=(g.y>>3)+0x1e; }
template<int n> INL void ghost(S&s,const Tab*T,int*task,Ev&ev){ Gh&g=s.g[n]; if(n==0?!g.st:g.st!=1) return; if(g.eye) return;
  if(n==0&&s.g[3].st){ int left=(0xf4-s.dots)&255; if(!s.b6&&T->elroy[0]>=left) s.b6=1; if(!s.b7&&T->elroy[1]>=left) s.b7=1; }
  g.tun=(T->nb[tix(g.l,g.h)]>>5)&1; int c;
  if(g.tun) c=rol(g.pt); else if(g.blue) c=rol(g.pb); else if(n==0&&s.b7) c=rol(s.el2); else if(n==0&&s.b6) c=rol(s.el1); else c=rol(g.pn);
  if(c){ ev.mv++; gmove<n>(s,T,task); } }
template<int n> INL void revive(S&s,int l,int h){ Gh&g=s.g[n]; g.nl=g.l=l; g.nh=g.h=h; g.st=g.eye=g.blue=0; }
template<int n> INL void eye(S&s,const Tab*T,int*task){ Gh&g=s.g[n]; int e=g.eye; if(!e) return; if(e==1){ gmove<n>(s,T,task); if(g.x==0x64&&g.y==0x80) g.eye=2; }
  else if(e==2){ g.x=add8(g.x,1); g.dir=g.nd=1; if(g.x==0x80){ if(n<2) revive<n>(s,0x2f,0x2e); else g.eye=3; } }
  else { const int k=n==2?2:0; g.y=add8(g.y,vh(k)); g.dir=g.nd=k; if(g.y==(n==2?0x90:0x70)){ revive<n>(s,0x2f,n==2?0x30:0x2c); g.dir=g.nd=1; } } }
INL void pac(S&s,const Tab*T,int joy,Ev&ev,int half){ if(s.c9d!=0xff){ s.c9d=(s.c9d-1)&255; return; } if(!(s.a6?rol(s.patb):rol(s.pat))) return; s.c9e=s.dots; int h=s.ph;
  if(h<0x21||h>=0x3b){ s.bf=1; if(joy&2) s.pd=s.pv=2; else if(joy&4) s.pd=s.pv=0; }
  else { int k=joy&2?2:joy&4?0:joy&1?3:joy&8?1:-1,use=0,nb=T->nb[tix(s.pl,h)],mid=(((s.pd&1)?s.px:s.py)&7)==4; if(k>=0) s.p3c=s.pw=k; else s.pw=s.pv;
    if(nb>>s.pw&1){ if(k<0){ if(mid){ ev.wall++; return; } use=1; s.pd=s.p3c; } else if((nb>>s.pv&1)&&mid){ ev.wall++; return; } } else use=1;
    if(use){ s.pv=s.pw; if(k>=0) s.pd=s.p3c; } }
  ev.pm++; int l=add8(s.px,vl(s.pv)); h=add8(s.py,vh(s.pv)); if(s.pd&1){ int q=h&7; if(q<4) h=add8(h,1); else if(q>4) h=add8(h,-1); } else { int q=l&7; if(q<4) l=add8(l,1); else if(q>4) l=add8(l,-1); }
  s.px=l; s.py=h; s.pl=(l>>3)+0x20; s.ph=(h>>3)+0x1e; { int w=s.bf; s.bf=0; if(w) return; }
  if(s.fruit&&s.d4&&l==0x94&&h==0x80){ ev.fruit=1; s.fruit=s.d3=0; }
  s.c9d=0xff; int a=taddr_(s.pl,s.ph); if(!hasdot(s,a)) return; int big=T->nb[tix(s.pl,s.ph)]>>7;
  s.dots=add8(s.dots,1); s.dot[a>>5]&=~(1u<<(a&31)); ev.dot=1; s.c9d=big?6:1; if(s.e12) s.gd=add8(s.gd,1); else if(!s.g[3].st){ if(s.g[2].st) s.e11=add8(s.e11,1); else if(s.g[1].st) s.e10=add8(s.e10,1); else s.e0f=add8(s.e0f,1); }
  if(big){ ev.en=1; ev.half=half; s.cb=T->blue; s.a6=1; s.g[0].blue=s.g[1].blue=s.g[2].blue=s.g[3].blue=1; s.g[0].rev=s.g[1].rev=s.g[2].rev=s.g[3].rev=1; s.b5=1; s.c8=0; s.d0=0; } }
template<int n> INL int touch(const S&s){ return !s.g[n].eye&&s.g[n].l==s.pl&&s.g[n].h==s.ph; }
template<int n> INL int near4(const S&s){ return !s.g[n].eye&&((s.g[n].x-s.px)&255)<4&&((s.g[n].y-s.py)&255)<4; }
INL int half(S&s,const Tab*T,int joy,Ev&ev,int hf){ int*task=hf?&ev.t1:&ev.t0;
  if(s.ab){ if(s.ab==1) s.g[0].eye=1; else if(s.ab==2) s.g[1].eye=1; else if(s.ab==3) s.g[2].eye=1; else s.g[3].eye=1; s.ab=0; }
  if(s.g[0].eye|s.g[1].eye|s.g[2].eye|s.g[3].eye){ eye<0>(s,T,task); eye<1>(s,T,task); eye<2>(s,T,task); eye<3>(s,T,task); }
  if(s.a4){ if(s.d1==0){ s.d1=1; s.frz=10; } else if(s.d1==2){ s.ab=s.a4; s.a4=0; s.d1=0; } return ALIVE_; }
  int b=touch<3>(s)?4:touch<2>(s)?3:touch<1>(s)?2:touch<0>(s)?1:0; if(!b&&s.a6) b=near4<3>(s)?4:near4<2>(s)?3:near4<1>(s)?2:near4<0>(s)?1:0;
  if(b){ s.a4=b; int bl=b==4?s.g[3].blue:b==3?s.g[2].blue:b==2?s.g[1].blue:s.g[0].blue; if(!bl){ s.a5=b; return DEAD_; } s.a5=0; s.d0=add8(s.d0,1); ev.eat=s.d0; return ALIVE_; } s.a5=0;
  pac(s,T,joy,ev,hf); ghost<0>(s,T,task,ev); ghost<1>(s,T,task,ev); ghost<2>(s,T,task,ev); ghost<3>(s,T,task,ev);
  if(s.a6){ int e=1; if(s.g[0].blue|s.g[1].blue|s.g[2].blue|s.g[3].blue){ s.cb=(s.cb-1)&0xffff; e=!s.cb; } if(e){ if(!s.g[0].eye) s.g[0].blue=0; if(!s.g[1].eye) s.g[1].blue=0; if(!s.g[2].eye) s.g[2].blue=0; if(!s.g[3].eye) s.g[3].blue=0; s.cb=s.a6=s.c8=s.d0=0; } }
  if(!s.g[1].st&&(s.e12?s.gd==7:s.e0f>=T->rel[0])) s.g[1].st=2;
  if(!s.g[2].st&&(s.e12?s.gd==0x11:s.e10>=T->rel[1])) s.g[2].st=3;
  if(!s.g[3].st){ if(s.e12){ if(s.gd==0x20) s.e12=0,s.gd=0; } else if(s.e11>=T->rel[2]) s.g[3].st=3; }
  return ALIVE_; }
template<int n> INL void leave(S&s){ Gh&g=s.g[n]; int st=g.st; if(st==1) return; if(n==0){ if(st) return; st=2; }
  if(st==0){ if(g.x==0x78||g.x==0x80) g.nd=g.w=g.dir^2; g.dir=g.nd; g.x=add8(g.x,vl(g.w)); g.y=add8(g.y,vh(g.w)); }
  else if(st==3){ const int k=n==2?0:2; g.y=add8(g.y,vh(k)); g.dir=g.nd=k; if(g.y==0x80) g.st=2; }
  else { g.x=add8(g.x,-1); g.dir=g.nd=3; if(g.x==0x64){ g.nl=0x2c; g.nh=0x2e; g.v=g.w=2; g.dir=g.nd=2; g.st=1; } } }
INL int vword(int k){ return (vl(k)&255)|(vh(k)&255)<<8; }
template<int n> INL void think(S&s,const Tab*T,Ev&ev,int task){ Gh&g=s.g[n]; if(!(task>>n&0x11)) return; int nb=T->nb[tix(g.nl,g.nh)],k;
  if(task>>n&1){ int back=g.nd^2; ev.ways=(ev.ways&~(3<<2*n|3<<(8+2*n)))|(g.nd&3)<<(8+2*n)|(((!(nb&1)&&back!=0)+(!(nb&2)&&back!=1)+(!(nb&4)&&back!=2)+(!(nb&8)&&back!=3))&3)<<2*n;
    int a=s.pl,b=s.ph,chase=(s.c1&1)||!T->play; if(n==0&&s.b6) chase=1;
    if(n==3){ if(!chase){ a=0x40; b=0x3b; } else if(((sq(s.pl-g.nl)+sq(s.ph-g.nh))&0xffff)<0x40){ a=0x40; b=0x3b; } }
    else if(!chase){ a=n==2?0x40:0x1d; b=n==0?0x22:n==1?0x39:0x20; }
    else if(n==1){ int v=(vword(s.pv)*4+(s.pl|s.ph<<8))&0xffff; a=v&255; b=v>>8; }
    else if(n==2){ int v=(vword(s.pv)*2+(s.pl|s.ph<<8))&0xffff; a=(2*(v&255)-s.g[0].nl)&255; b=(2*(v>>8)-s.g[0].nh)&255; }
    k=choose(nb,g.nl,g.nh,a,b,g.nd); }
  if(task>>n&1) g.nd=g.w=k;
  if(task>>n&0x10){ if(g.eye) k=choose(nb,g.nl,g.nh,0x2c,0x2e,g.nd); else { s.r=(s.r*5+1)&0x1fff; k=T->rom[s.r]&3; int back=g.nd^2; for(int i=0;i<4;i++){ if(k!=back&&!(nb>>k&1)) break; k=(k+1)&3; } } g.nd=g.w=k; } }
INL int step(S&s,const Tab*T,int joy,Ev&ev){ ev.t0=ev.t1=ev.en=ev.half=ev.fruit=ev.dot=ev.eat=ev.ways=ev.mv=ev.pm=ev.wall=0; if(s.d4&&++s.ft>600) s.d4=s.fruit=s.d3=0; /* the fruit's timer: gone 541-600 frames after it appeared, the exact frame depends on the clock */ if(++s.tick==6){ s.tick=0; if(s.frz&&!--s.frz) s.d1=add8(s.d1,1); }
  if(half(s,T,joy,ev,0)) return DEAD_; if(half(s,T,joy,ev,1)) return DEAD_;
  if(s.c9e!=s.dots) s.idle=0; else { s.idle=(s.idle+1)&0xffff; if(s.idle==T->idle){ s.idle=0; if(!s.g[1].st) s.g[1].st=2; else if(!s.g[2].st) s.g[2].st=3; else if(!s.g[3].st) s.g[3].st=3; } }
  if(!s.a4){ int c=s.house>>7; s.house=(s.house<<1|c)&255; if(c){ leave<0>(s); leave<1>(s); leave<2>(s); leave<3>(s); } }
  s.c4=add8(s.c4,1); if(s.c4==8){ s.c4=0; s.c0^=1; }
  if(!s.a6&&s.c1!=7){ s.c2=(s.c2+1)&0xffff; if(s.c2==T->times[s.c1&7]){ s.c1=add8(s.c1,1); s.g[0].rev=s.g[1].rev=s.g[2].rev=s.g[3].rev=1; } }
  if(!s.d4&&((s.dots==70&&!s.e0c)||(s.dots==170&&!s.e0d))){ if(s.dots==70) s.e0c=1; else s.e0d=1; s.fruit=0x94; s.d3=0x80; s.d4=1; s.ft=0; }
  if(ev.t0){ think<0>(s,T,ev,ev.t0); think<1>(s,T,ev,ev.t0); think<2>(s,T,ev,ev.t0); think<3>(s,T,ev,ev.t0); }
  if(ev.t1){ think<0>(s,T,ev,ev.t1); think<1>(s,T,ev,ev.t1); think<2>(s,T,ev,ev.t1); think<3>(s,T,ev,ev.t1); }
  return ALIVE_; }
// the random player (bpolicy in bot.h), same random numbers
INL u32 rnd(u32&r){ r^=r<<13; r^=r>>17; r^=r<<5; return r; }
// One frame under the rule for a person. The stick always points somewhere; a new direction may be taken only while it is closed at Pac-Man's tile and he already runs in the old one,
// and it is then held until he turns; never back, never standing at a wall. Pressed earlier or later inside that time the path is the same. The window of a turn: frames since the last turn, or since the direction was last open.
// In the pause after an eaten ghost every direction may be taken, also back: it takes effect with the first step afterwards. No choice in the tunnel.
// stk: the stick, tn: frames since the last turn, cl: for each direction (8 bits) frames since it was open, wm: smallest window so far. Returns 2 for a push that is not allowed.
INL int dirof2(int j){ return j==4?0:j==8?1:j==2?2:3; } INL u32 clk_(u32 c,int k){ return c>>(8*k)&255; }
INL void hinit(S&s){ s.stk=-1; s.tn=255; s.wm=255; s.cl=0xffffffffu; }
INL int hstep(S&s,const Tab*T,int joy,int wmin,Ev&ev){ const int k=dirof2(joy); const bool in=s.ph>=0x21&&s.ph<0x3b; const int nb=in?T->nb[tix(s.pl,s.ph)]&15:0; if(s.stk<0){ if(k&1) return 2; s.stk=k; } else if(s.a4){ s.stk=k; s.tn=255; s.cl=0xffffffffu; } else if(k!=s.stk){ if(!in||s.stk!=s.pv||k==(s.stk^2)||!(nb>>k&1)) return 2; s.stk=k; }
  const int v0=s.pv; const int r=step(s,T,joy,ev); if(r) return r; if(ev.wall) return 2; if(s.pv!=v0){ int w=clk_(s.cl,s.pv); if(s.tn<w) w=s.tn; if(w<wmin) return 2; if(w<s.wm) s.wm=w; s.tn=0; } if(s.tn<255) s.tn++;
  if(in&&!s.a4) for(int q=0;q<4;q++){ const u32 c=clk_(s.cl,q); if(nb>>q&1){ if(c<255) s.cl+=1u<<(8*q); } else if(q!=s.stk||s.pv==s.stk) s.cl&=~(255u<<(8*q)); } return ALIVE_; }
INL int joyof(int k){ return k==0?4:k==1?8:k==2?2:1; } INL int dirof(int j){ return j==4?0:j==8?1:j==2?2:3; }
INL int policy(const S&s,const Tab*T,int d,int greedy,u32&r){ if((s.px&7)!=4||(s.py&7)!=4) return d; int l=s.pl,h=s.ph; if(h<0x22||h>0x39) return d;
  if((int)(rnd(r)&15)<greedy){ int b=99,bk=-1,o=rnd(r)&3; for(int i=0;i<4;i++){ int k=i^o,l2=l,h2=h; for(int t=1;t<b&&t<9;t++){ if(T->nb[tix(l2,h2)]>>k&1) { h2+=vh(k); break; } l2+=vl(k); h2+=vh(k); if(h2<0x21||h2>0x3a) break; if(hasdot(s,taddr_(l2,h2))){ b=t; bk=k; break; } } } if(bk>=0) return joyof(bk); }
  int cur=dirof(d),nb=T->nb[tix(l,h)]; for(int i=0;i<6;i++){ int k=rnd(r)&3; if(k==(cur^2)&&(rnd(r)&7)) continue; if(!(nb>>k&1)) return joyof(k); } return d; }
