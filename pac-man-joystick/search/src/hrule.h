// The rule of a pattern a person can play. Behind play.h, for the processor and the card.
// The stick always holds one direction (want). It changes only
//  (a) when Pac-Man has just entered the tile BEFORE a junction or corner: the choice for the tile ahead (straight on or an open side) is held until he has turned;
//  (b) once during the pause after an eaten ghost: keep, or turn back;
//  (c) in the first frame of the level: left or right.
// No turning back in a corridor, no waiting. A push at any moment between the last opening of that direction (or the turn before) and the entry into the tile of the turn gives the same play.
//  (d) WAITS (only if mw>0): at most mw times it may run into a wall with the stick held (a corner or the end of a T) and stand there, 1 to MWAIT frames; then a push to any open side, back too. The frame of that push is a choice of its own.
#pragma once
enum { MWAIT=240 };
struct Hs { signed char want,lastd; unsigned char ll,lh,paused; unsigned char mw,nw,hold; short ws,wt[2]; };
INL void h_init(const S&s,Hs&h){ h.want=2; h.lastd=-1; h.ll=h.lh=0; h.paused=0; h.mw=h.nw=h.hold=0; h.ws=h.wt[0]=h.wt[1]=0; }
// number of choices before the next frame (1: nothing to choose). kind: 1 start, 2 pause, 3 junction. opt[] directions; opt[0] is "straight on"/"keep" if possible
INL int h_opts(const S&s,const Tab*T,Hs&h,int*opt,int&kind){ kind=0;
  if(h.lastd<0){ h.lastd=s.pd&3; h.ll=s.pl; h.lh=s.ph; kind=1; opt[0]=2; opt[1]=0; return 2; }
  if(s.a4){ if(h.paused) return 1; h.paused=1; kind=2; opt[0]=h.want; opt[1]=(s.pd&3)^2; return opt[0]==opt[1]?1:2; } h.paused=0;
  const int d=s.pd&3; if(d!=h.want) return 1;
  if(h.hold==2){ kind=4; const int b=T->nb[tix(s.pl,s.ph)]; int n=0; if(h.ws<MWAIT) opt[n++]=8; for(int k=0;k<4;k++) if(k!=d&&!(b>>k&1)) opt[n++]=k; if(n==1&&opt[0]!=8){ h.want=opt[0]; h.wt[h.nw-1]=h.ws; h.hold=0; } return n; } if(h.ll==s.pl&&h.lh==s.ph&&h.lastd==d) return 1; h.ll=s.pl; h.lh=s.ph; h.lastd=d;
  const int l=s.pl+vl(d),q=s.ph+vh(d); if(s.ph<0x21||s.ph>=0x3b||q<0x21||q>=0x3b) return 1; if(T->nb[tix(s.pl,s.ph)]>>d&1) return 1; const int nb=T->nb[tix(l,q)]; int n=0; if(!(nb>>d&1)) opt[n++]=d; for(int k=0;k<4;k++) if(k!=d&&k!=(d^2)&&!(nb>>k&1)) opt[n++]=k; if((nb>>d&1)&&h.nw<h.mw) opt[n++]=d|4;
  kind=3; if(n==1) h.want=opt[0]; return n; }
// take choice o (from opt); true: it is a digit of the path (waiting one more frame is not, the length stands in wt)
INL int h_take(Hs&h,int kind,int o){ if(kind==4){ if(o==8){ h.ws++; return 0; } h.wt[h.nw-1]=h.ws; h.hold=0; h.want=o; return 1; } if(o&4){ h.hold=1; h.nw++; h.ws=0; h.want=o&3; return 1; } h.want=o; return 1; }
// after a step: does it stand at the wall now?
INL void h_after(Hs&h,int wall){ if(h.hold==1&&wall) h.hold=2; }

// a ghost stands on the energizer that was just eaten: it is eaten in the next frame, whose interrupt then falls into the addition of the 50 points. Without it nothing can be lost
INL int ghoston(const S&s,const Tab*T,int joy){ S y=s; Ev z; return step(y,T,joy,z)==0&&z.eat!=0; }
