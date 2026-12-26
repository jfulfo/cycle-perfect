// Z80 written from the Zilog manual's machine cycles, one clock at a time on the pins of Board. Written apart from ../z80core.inc, the processor of the fast model.
#include "board.h"
struct Cpu { Board&b; u8 r[8]; /*B C D E H L - A*/ u8 f=0xff; u8 r2[8],f2=0; u16 ix=0xffff,iy=0xffff,sp=0xffff,pc=0; u8 I=0,R=0; bool iff1=false,iff2=false,halt=false,eiL=false; int im=0;
  const u8*rom; long t=0; /* T states since the start */ bool intS=false; long waits=0,reads=0,irqs=0;
  i64 mWait=1e12,mInt=1e12,mRes=1e12,mData=1e12,hWait=1e12; long insT=0; int ph=0; long tph[2]={0,0};
  Cpu(Board&bb,const u8*ro):b(bb),rom(ro){ for(int i=0;i<8;i++) r[i]=r2[i]=0; r[7]=0xff; }
  void setm(i64&m,i64 v){ if(v<m) m=v; }
  void T1(){ b.rise(); t++; sampleInt(); } // rising edge = start of a T state; INT is latched at the rise of the last T state of an instruction
  void sampleInt(){ intS=!b.n[IRQN]; i64 d=b.now-b.last[IRQN]; if(d>0) setm(mInt,d); }
  void adr(u16 a){ b.A=a; b.sched(A14,a>>14&1); b.sched(A12,a>>12&1); }
  bool waitS(){ i64 d=b.now-b.last[WAITN]; setm(mWait,d); return !b.n[WAITN]; }
  u8 m1(){ T1(); if(rf){ b.sched(RFSHN,1); rf=false; } adr(pc); b.sched(M1N,0); b.fall(); b.sched(MREQN,0); b.sched(RDN,0); T1(); b.fall(); while(waitS()){ waits++; T1(); b.fall(); }
    T1(); u8 v=rom[pc&0x3fff]; b.sched(MREQN,1); b.sched(RDN,1); b.sched(M1N,1); adr(I<<8|R); b.sched(RFSHN,0); b.fall(); b.sched(MREQN,0); T1(); b.fall(); b.sched(MREQN,1); /* refresh ends with the next T1 */ rf=true; R=(R&0x80)|((R+1)&0x7f); pc++; return v; }
  bool rf=false; 
  void idle(int n){ while(n--){ T1(); if(rf){ b.sched(RFSHN,1); rf=false; } } }
  u8 rd(u16 a){ T1(); if(rf){ b.sched(RFSHN,1); rf=false; } adr(a); b.fall(); b.sched(MREQN,0); b.sched(RDN,0); T1(); b.fall(); while(waitS()){ waits++; T1(); b.fall(); }
    T1(); b.fall(); u8 v; if(a&0x4000){ reads++; if(b.n[WREQN]) { fprintf(stderr,"read latch not driving at T %ld a %04X\n",t,a); exit(3); } setm(mData,b.now-std::max(b.last[H2],b.last[WREQN])); v=b.u6; } else v=rom[a&0x3fff]; b.sched(MREQN,1); b.sched(RDN,1); return v; }
  void wr(u16 a,u8 v){ long w0=b.wrN; T1(); if(rf){ b.sched(RFSHN,1); rf=false; } adr(a); b.fall(); b.sched(MREQN,0); b.D=v; T1(); b.fall(); b.sched(WRN,0); while(waitS()){ waits++; T1(); b.fall(); }
    T1(); b.fall(); b.sched(WRN,1); b.sched(MREQN,1); chk=w0; ca=a; nwr++; }
  long chk=0,nwr=0; u16 ca=0;
  void io(u16 a,bool w,u8 v){ T1(); if(rf){ b.sched(RFSHN,1); rf=false; } adr(a); T1(); b.sched(IORQN,0); if(w){ b.sched(WRN,0); b.D=v; } T1(); b.fall(); while(waitS()){ T1(); b.fall(); } T1(); b.fall(); b.sched(IORQN,1); if(w) b.sched(WRN,1); if(w) b.vec=v; } // OUT: U7 of the 285 latches at the end of IORQ
  // flags
  enum{C=1,N=2,P=4,X=8,H=16,Y=32,Z=64,S=128};
  static bool par(u8 v){ return !(__builtin_popcount(v)&1); } static u8 sz(u8 v){ return (v&(S|X|Y))|(v?0:Z); }
  void alu(int op,u8 v){ u8 a=r[7]; int c=f&1; if(op<2){ int q=a+v+(op==1?c:0); f=sz(q)|(((a&15)+(v&15)+(op==1?c:0))>15?H:0)|((~(a^v)&(a^q)&128)?P:0)|(q>255?C:0); r[7]=q; }
    else if(op==2||op==3||op==7){ int bw=op==3?c:0; int q=a-v-bw; f=sz(q)|N|(((a&15)-(v&15)-bw)<0?H:0)|(((a^v)&(a^q)&128)?P:0)|(q<0?C:0); if(op!=7) r[7]=q; else f=(f&~(X|Y))|(v&(X|Y)); }
    else { a= op==4?a&v: op==5?a^v: a|v; r[7]=a; f=sz(a)|(par(a)?P:0)|(op==4?H:0); } }
  u8 inc(u8 v){ u8 q=v+1; f=(f&C)|sz(q)|((v&15)==15?H:0)|(v==127?P:0); return q; } u8 dec(u8 v){ u8 q=v-1; f=(f&C)|sz(q)|N|((v&15)==0?H:0)|(v==128?P:0); return q; }
  u8 rot(int op,u8 v){ int c; u8 q; switch(op){ case 0:c=v>>7;q=v<<1|c;break; case 1:c=v&1;q=v>>1|c<<7;break; case 2:c=v>>7;q=v<<1|(f&1);break; case 3:c=v&1;q=v>>1|(f&1)<<7;break; case 4:c=v>>7;q=v<<1;break; case 5:c=v&1;q=(v>>1)|(v&128);break; case 6:c=v>>7;q=v<<1|1;break; default:c=v&1;q=v>>1; } f=sz(q)|(par(q)?P:0)|c; return q; }
  bool cc(int c){ bool v= c<2?f&Z: c<4?f&C: c<6?f&P: f&S; return (c&1)?v:!v; }
  u16 pr(int i){ return r[i*2]<<8|r[i*2+1]; } void setpr(int i,u16 v){ r[i*2]=v>>8; r[i*2+1]=v; }
  u16 hlx(int px){ return px==0?pr(2):px==1?ix:iy; } void sethlx(int px,u16 v){ if(px==0) setpr(2,v); else if(px==1) ix=v; else iy=v; }
  u16 rp(int i,int px){ return i==2?hlx(px):i==3?sp:pr(i); } void setrp(int i,u16 v,int px){ if(i==2) sethlx(px,v); else if(i==3) sp=v; else setpr(i,v); }
  u16 add16(u16 a,u16 c){ u32 q=a+c; f=(f&(S|Z|P))|(((a&0xfff)+(c&0xfff))>0xfff?H:0)|(q>>16&1)|(q>>8&(X|Y)); return q; }
  u8 im8(){ return rd(pc++); } u16 im16(){ u8 l=im8(); return l|im8()<<8; }
  void push(u16 v){ wr(--sp,v>>8); wr(--sp,v); } u16 pop(){ u8 l=rd(sp++); return l|rd(sp++)<<8; }
  u8 g8(int i,int px){ return px&&(i==4||i==5)?(i==4?hlx(px)>>8:hlx(px)):r[i]; } void s8_(int i,u8 v,int px){ if(px&&(i==4||i==5)){ u16 h=hlx(px); h=i==4?(h&255)|v<<8:(h&0xff00)|v; sethlx(px,h);} else r[i]=v; }
  void bad(const char*s,int op){ fprintf(stderr,"opcode not in the core: %s %02X at %04X\n",s,op,pc); exit(4); }
  void daa(){ u8 a=r[7],k=0; bool c=f&C; if((f&H)||(a&15)>9) k|=6; if(c||a>0x99){ k|=0x60; c=true; } u8 q= f&N?a-k:a+k; f=sz(q)|(par(q)?P:0)|(f&N)|(c?C:0)|((a^q)&H); r[7]=q; }
  // one instruction, or the acceptance of an interrupt; returns true if it was an interrupt
  bool step(){ if(intS&&iff1&&!eiL){ if(halt){ halt=false; pc++; } irqs++; iff1=iff2=false; // acknowledge: T1 T2 Tw Tw T3 T4 + 1
      T1(); if(rf){ b.sched(RFSHN,1); rf=false; } adr(pc); b.sched(M1N,0); T1(); T1(); b.fall(); b.sched(IORQN,0); T1(); b.fall(); if(waitS()){ fprintf(stderr,"wait in the acknowledge\n"); exit(5);} T1(); u8 v=b.vec; b.sched(M1N,1); b.sched(IORQN,1); adr(I<<8|R); b.sched(RFSHN,0); b.fall(); b.sched(MREQN,0); T1(); b.fall(); b.sched(MREQN,1); rf=true; T1(); b.sched(RFSHN,1); rf=false; R=(R&0x80)|((R+1)&0x7f); push(pc); if(im!=2) bad("IM",im); u16 a=I<<8|v; u8 l=rd(a); pc=l|rd(a+1)<<8; return true; }
    eiL=false; if(halt){ pc++; m1(); pc-=2; return false; } /* the chip fetches the byte behind HALT again and again */
    int px=0; u8 op=m1(); while(op==0xDD||op==0xFD){ if(rf){} px=op==0xDD?1:2; op=m1x(); } exec(op,px); return false; }
  u8 m1x(){ return m1(); }
  void exec(u8 op,int px){ int x=op>>6,y=op>>3&7,z=op&7;
    if(op==0xCB){ if(px){ s8 d=im8(); u8 o=im8(); idle(2); u16 a=hlx(px)+d; u8 v=rd(a); idle(1); cbm(o,a,v); return; } u8 o=m1x(); int yy=o>>3&7,zz=o&7; if(zz==6){ u16 a=pr(2); u8 v=rd(a); idle(1); cbm(o,a,v); return; }
      u8 v=r[zz]; switch(o>>6){ case 0: r[zz]=rot(yy,v); break; case 1: bit(yy,v,v); break; case 2: r[zz]=v&~(1<<yy); break; default: r[zz]=v|1<<yy; } return; }
    if(op==0xED){ ed(m1x()); return; }
    auto ea=[&]()->u16{ if(!px) return pr(2); s8 d=im8(); idle(5); return hlx(px)+d; };
    if(x==1){ if(op==0x76){ halt=true; pc--; return; } if(z==6){ r[y]=rd(ea()); return; } if(y==6){ u16 a=ea(); wr(a,r[z]); return; } s8_(y,g8(z,px),px); return; }
    if(x==2){ alu(y,z==6?rd(ea()):g8(z,px)); return; }
    if(x==0) switch(z){
      case 0: if(y==0) return; if(y==1){ std::swap(r[7],r2[7]); std::swap(f,f2); return; } if(y==2){ idle(1); s8 d=im8(); if(--r[0]){ idle(5); pc+=d; } return; } { s8 d=im8(); if(y==3||cc(y-4)){ idle(5); pc+=d; } } return;
      case 1: if(y&1){ sethlx(px,add16(hlx(px),rp(y>>1,px))); idle(7); } else setrp(y>>1,im16(),px); return;
      case 2: switch(y){ case 0: wr(pr(0),r[7]); return; case 1: r[7]=rd(pr(0)); return; case 2: wr(pr(1),r[7]); return; case 3: r[7]=rd(pr(1)); return; case 4:{ u16 a=im16(),v=hlx(px); wr(a,v); wr(a+1,v>>8); return; } case 5:{ u16 a=im16(); u8 l=rd(a); sethlx(px,l|rd(a+1)<<8); return; } case 6:{ u16 a=im16(); wr(a,r[7]); return; } default:{ u16 a=im16(); r[7]=rd(a); return; } }
      case 3: idle(2); setrp(y>>1,rp(y>>1,px)+((y&1)?-1:1),px); return;
      case 4: case 5: if(y==6){ u16 a=ea(); u8 v=rd(a); idle(1); wr(a,z==4?inc(v):dec(v)); } else s8_(y,z==4?inc(g8(y,px)):dec(g8(y,px)),px); return;
      case 6: if(y==6){ if(px){ s8 d=im8(); u8 n=im8(); idle(2); wr(hlx(px)+d,n); } else { u8 n=im8(); wr(pr(2),n); } } else s8_(y,im8(),px); return;
      default: { u8 a=r[7]; switch(y){ case 0:case 1:case 2:case 3:{ u8 k=f&(S|Z|P); r[7]=rot(y,a); f=k|(f&C)|(r[7]&(X|Y)); return; } case 4: daa(); return; case 5: r[7]=~a; f=(f&(S|Z|P|C))|H|N|(r[7]&(X|Y)); return; case 6: f=(f&(S|Z|P))|C|(a&(X|Y)); return; default: f=(f&(S|Z|P))|((f&C)?H:C)|(a&(X|Y)); return; } } }
    switch(z){ // x==3
      case 0: idle(1); if(cc(y)) pc=pop(); return;
      case 1: if(!(y&1)){ u16 v=pop(); if(y==6){ r[7]=v>>8; f=v; } else if(y==4) sethlx(px,v); else setpr(y>>1,v); return; } if(y==1){ pc=pop(); return; } if(y==3){ for(int i=0;i<6;i++) std::swap(r[i],r2[i]); return; } if(y==5){ pc=hlx(px); return; } idle(2); sp=hlx(px); return;
      case 2: { u16 a=im16(); if(cc(y)) pc=a; return; }
      case 3: switch(y){ case 0: pc=im16(); return; case 2:{ u8 n=im8(); io(r[7]<<8|n,true,r[7]); return; } case 3: im8(); bad("IN",op); return; case 4:{ u8 l=rd(sp),h=rd(sp+1); idle(1); u16 v=hlx(px); wr(sp+1,v>>8); wr(sp,v); idle(2); sethlx(px,l|h<<8); return; } case 5: for(int i=0;i<2;i++) std::swap(r[2+i],r[4+i]); return; case 6: iff1=iff2=false; return; default: iff1=iff2=true; eiL=true; return; }
      case 4: { u16 a=im16(); if(cc(y)){ idle(1); push(pc); pc=a; } return; }
      case 5: if(!(y&1)){ idle(1); push(y==6?(r[7]<<8|f):y==4?hlx(px):pr(y>>1)); return; } { u16 a=im16(); idle(1); push(pc); pc=a; return; }
      case 6: alu(y,im8()); return;
      default: idle(1); push(pc); pc=y*8; return; } }
  typedef int8_t s8;
  void bit(int n,u8 v,u8 xy){ bool s=v>>n&1; f=(f&C)|H|(s?0:Z|P)|(n==7&&s?S:0)|(xy&(X|Y)); }
  void cbm(u8 o,u16 a,u8 v){ int y=o>>3&7; switch(o>>6){ case 0: wr(a,rot(y,v)); break; case 1: bit(y,v,a>>8); break; case 2: wr(a,v&~(1<<y)); break; default: wr(a,v|1<<y); } }
  void ed(u8 o){ int y=o>>3&7,z=o&7; if((o>>6)==1) switch(z){
      case 2: { u16 h=pr(2),v=rp(y>>1,0); int c=f&1; idle(7); u32 q; if(y&1){ q=h+v+c; f=((q>>8)&(S|X|Y))|((q&0xffff)?0:Z)|(((h&0xfff)+(v&0xfff)+c)>0xfff?H:0)|((~(h^v)&(h^q)&0x8000)?P:0)|(q>>16&1); } else { q=h-v-c; f=((q>>8)&(S|X|Y))|((q&0xffff)?0:Z)|N|(((h&0xfff)-(v&0xfff)-c)&0x1000?H:0)|(((h^v)&(h^q)&0x8000)?P:0)|(q>>16&1); } setpr(2,q); return; }
      case 3: { u16 a=im16(); if(y&1){ u8 l=rd(a); setrp(y>>1,l|rd(a+1)<<8,0); } else { u16 v=rp(y>>1,0); wr(a,v); wr(a+1,v>>8); } return; }
      case 4: { u8 a=r[7]; r[7]=0; alu(2,a); return; } case 5: pc=pop(); iff1=iff2; return; case 6: im= y&3?(y&3)-1:0; return;
      case 7: if(y==0){ idle(1); I=r[7]; return; } if(y==1){ idle(1); R=r[7]; return; } if(y==2||y==3){ idle(1); r[7]=y==2?I:R; f=(f&C)|sz(r[7])|(iff2?P:0); return; }
        if(y==4||y==5){ u16 a=pr(2); u8 v=rd(a); idle(4); u8 A_=r[7]; if(y==4){ wr(a,v>>4|A_<<4); r[7]=(A_&0xf0)|(v&15); } else { wr(a,v<<4|(A_&15)); r[7]=(A_&0xf0)|v>>4; } f=(f&C)|sz(r[7])|(par(r[7])?P:0); return; }
      default: bad("ED",o); }
    if((o>>6)==2&&y>=4&&z<2){ int d=(y&1)?-1:1; u16 h=pr(2),bc=pr(0)-1; u8 v=rd(h); setpr(2,h+d); setpr(0,bc); if(z==0){ u16 de=pr(1); wr(de,v); idle(2); setpr(1,de+d); u8 q=v+r[7]; f=(f&(S|Z|C))|(bc?P:0)|(q&X)|((q&2)?Y:0); if(y>=6&&bc){ idle(5); pc-=2; } }
      else { idle(5); u8 q=r[7]-v; bool h_=(r[7]&15)<(v&15); u8 w=q-h_; f=(f&C)|N|(q&S)|(q?0:Z)|(h_?H:0)|(bc?P:0)|(w&X)|((w&2)?Y:0); if(y>=6&&bc&&q){ idle(5); pc-=2; } } return; }
    bad("ED",o); }
};
