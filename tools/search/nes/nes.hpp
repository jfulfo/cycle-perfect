// Small NES emulator for searches: mappers 0, 1, 2, 4, 5, 9. The processor is in cpu.hpp. The picture chip is timed per line, with the
// sprite-0 hit worked out per line. Alarms (T_...) tell when a program runs in RAM, jams, meets a BRK, or runs into the middle of an instruction.
//
// Parts marked [BizHawk] were written after these source files of BizHawk 2.11.1 (src/BizHawk.Emulation.Cores), by the BizHawk team, MIT License,
// Copyright (c) BizHawk team, full text in LICENSE-BIZHAWK.txt:
//   Consoles/Nintendo/NES: APU.cs, NES.Core.cs (sample channel), PPU.cs, PPU.run.cs, PPU.regs.cs (picture chip), Boards/ExROM.cs (mapper 5); CPUs/MOS 6502X/Execute.cs (interrupts)
#pragma once
#include "cpu.hpp"
#include <cstring>
#include <cstdio>
#include <cstdlib>
static bool EXPB=getenv("EXPB")!=0; // [BizHawk] ExROM.cs, NES.Core.cs: environment EXPB=1: BizHawk answers E0 on the open bits of $4016/4017 with chip 5, real bus 40
static u8 PRG[0x80000], CHR[0x80000]; static u32 PRGN,CHRN; static int MAPPER,MIRH; static bool CHRRAM;
static const u64 NEVER=~0ull;
enum { T_RAMEXEC=1, T_JAM=2, T_BRK=4, T_STACK=8, T_MISALIGN=16, T_WRAMEXEC=32, T_IOEXEC=64, T_OFF=128 };
struct Nes : Cpu<Nes> {
  u8 ram[2048], wram[0x2000], vram[4096], pal[32], oam[256], chrram[0x2000], ex[1024];
  u8 ctrl,mask,vbl,hit,oamaddr,fx,w,rbuf,ppudb; u16 v,t; u8 odd;
  u8 strobe,sh1,sh2,pad,pad2;
  // mapper
  u8 m1sh,m1n,m1ctl,m1c0,m1c1,m1p; u64 m1last; u8 m3sel,m3r[8],m3mir,m3lat,m3cnt,m3rel,m3en; 
  u8 p5mode,c5mode,ex5mode,nt5,fillt,filla,p5r[5],irq5l,irq5en,irq5pend,inframe,line5,abm,mul5a,mul5b,c5hi; u16 c5s[8],c5b[4]; u8 lastset5;
  u8 m2p; u8 irq; u8 ipoll; u8 brt; u8 iod; u64 irqt,i5t; static int IR5,IL5; static u8*LG; static int IDOT; int lineno;
  u32 pm[4], cs[8], cb[8]; u8 ntm[4]; // PRG offsets per 8K (bit31 = wram), CHR 1K offsets for sprites / background, nametable page
  u64 cyc, fs; int ln; u8 evk; u64 ev, nmi_at, hit_at; u8 dmc_on; u16 dmc_left; u64 dmc_next; u8 dreg[4];
  u64 ov_at; u64 obl,obh; u32 frame; u32 trip; u16 trip_pc, trip_from; u8 trip_op,trip_bank; u8 boundary; u8 smin; u32 nmis; u32 lag; u8 polled;
  u16 lastpc;
  inline u16 brkvec(){ return nmi_at<=cyc-2 ? 0xFFFA : 0xFFFE; }
  // Names that the search programs use and that have no effect here: MES=1 stood for the sample rules of Mesen, which are left out (see README.md);
  // the others are test switches of earlier versions.
  static inline int MES=0,OVF=1,RX=-1,S1=1,S2=1,RK=0,RS=1,EB=1;
  static inline int DT0=1020; // start of the sample clock, [BizHawk] APU.cs
  void bad(u32 f){ if(!trip){ trip|=f; trip_pc=pc; trip_from=lastpc; } trip|=f; }
  // ---- mapping
  void map(){
    u32 last=PRGN/0x2000-1;
    #define P8(b) (((b)&last)*0x2000)
    switch(MAPPER){
      case 0: for(int i=0;i<4;i++) pm[i]=(i*0x2000)%PRGN; break;
      case 2: pm[0]=P8(m2p*2); pm[1]=P8(m2p*2+1); pm[2]=P8(last-1); pm[3]=P8(last); break;
      case 9: pm[0]=P8(m2p); pm[1]=P8(last-2); pm[2]=P8(last-1); pm[3]=P8(last); break;
      case 1: { int b=m1p&15; int md=(m1ctl>>2)&3; u32 lo,hi; if(md<2){ lo=(b&~1)*2; hi=lo+2; } else if(md==2){ lo=0; hi=b*2; } else { lo=b*2; hi=last-1; } pm[0]=P8(lo); pm[1]=P8(lo+1); pm[2]=P8(hi); pm[3]=P8(hi+1);
        u32 a=m1c0,c=m1c1; if(!(m1ctl&16)){ a&=~1; c=a+1; } for(int i=0;i<4;i++){ cs[i]=a*0x1000+i*0x400; cs[i+4]=c*0x1000+i*0x400; } 
        static const u8 mm[4][4]={{0,0,0,0},{1,1,1,1},{0,1,0,1},{0,0,1,1}}; memcpy(ntm,mm[m1ctl&3],4); } break;
      case 4: { u32 a=m3r[6],b=m3r[7]; if(m3sel&0x40){ pm[0]=P8(last-1); pm[2]=P8(a); } else { pm[0]=P8(a); pm[2]=P8(last-1); } pm[1]=P8(b); pm[3]=P8(last);
        int x_=(m3sel&0x80)?4:0; u32 q[8]={(u32)(m3r[0]&~1),(u32)(m3r[0]|1),(u32)(m3r[1]&~1),(u32)(m3r[1]|1),m3r[2],m3r[3],m3r[4],m3r[5]}; for(int i=0;i<8;i++) cs[i^x_]=q[i]*0x400;
        static const u8 mm[2][4]={{0,1,0,1},{0,0,1,1}}; memcpy(ntm,mm[m3mir&1],4); } break;
      case 5: { auto R=[&](int r,u32 add,u32 msk)->u32{ u8 q=p5r[r]; if(!(q&0x80)&&r!=4) return 0x80000000u; return P8(((q&0x7F)&~msk)|add); };
        switch(p5mode&3){ case 0: for(int i=0;i<4;i++) pm[i]=R(4,i,3); break; case 1: pm[0]=R(2,0,1);pm[1]=R(2,1,1);pm[2]=R(4,0,1);pm[3]=R(4,1,1); break;
          case 2: pm[0]=R(2,0,1);pm[1]=R(2,1,1);pm[2]=R(3,0,0);pm[3]=R(4,0,0); break; default: pm[0]=R(1,0,0);pm[1]=R(2,0,0);pm[2]=R(3,0,0);pm[3]=R(4,0,0); }
        for(int i=0;i<8;i++){ int m_=c5mode&3; u32 q,o; if(m_==3){q=c5s[i];o=q*0x400;} else if(m_==2){ q=c5s[i|1]; o=q*0x800+(i&1)*0x400; } else if(m_==1){ q=c5s[i|3]; o=q*0x1000+(i&3)*0x400; } else { q=c5s[7]; o=q*0x2000+i*0x400; } cs[i]=o;
          int j=i&3; if(m_==3){o=c5b[j]*0x400;} else if(m_==2){ o=c5b[j|1]*0x800+(j&1)*0x400; } else if(m_==1){ o=c5b[3]*0x1000+j*0x400; } else o=c5b[3]*0x2000+i*0x400; cb[i]=o; }
        for(int i=0;i<4;i++) ntm[i]=(nt5>>(2*i))&3; } break;
    }
    if(MAPPER!=5){ if(MAPPER==0||MAPPER==2){ for(int i=0;i<8;i++) cs[i]=i*0x400; } if(MAPPER!=1&&MAPPER!=4&&MAPPER!=9){ for(int i=0;i<4;i++) ntm[i]= MIRH? i>>1 : i&1; } memcpy(cb,cs,sizeof cb); }
  }
  u8 chr(u16 a_,bool spr){ a_&=0x1FFF; u32 o=((spr||MAPPER!=5||!(ctrl&0x20))?cs:cb)[a_>>10]+(a_&0x3FF); return CHRRAM? chrram[o&0x1FFF] : CHR[o%CHRN]; }
  u8 ntrd(u16 a_){ int p_=ntm[(a_>>10)&3]; a_&=0x3FF; if(p_<2) return vram[p_*1024+a_]; if(p_==2) return (ex5mode&2)?0:ex[a_]; return a_<0x3C0?fillt:(filla&3)*0x55; }
  void ntwr(u16 a_,u8 d){ int p_=ntm[(a_>>10)&3]; a_&=0x3FF; if(p_<2) vram[p_*1024+a_]=d; else if(p_==2&&!(ex5mode&2)) ex[a_]=d; }
  // ---- PPU, one event per step: k=0 line start (0..239), 1 dot 256, 2 vblank on, 3 vblank off, 4 dot 304 of 261, 5 end of frame
  bool rend(){ return mask&0x18; }
  // [BizHawk] PPU.regs.cs, ExROM.cs: address counter as it stands at cycle n while a line is drawn (line start value v, +2 tiles prefetched, one step every 8 dots)
  static int VDOT;
  static void vinc(u16&v){ if((v&0x7000)!=0x7000) v+=0x1000; else { v&=~0x7000; int y_=(v&0x3E0)>>5; if(y_==29){y_=0;v^=0x800;} else if(y_==31) y_=0; else y_++; v=(v&~0x3E0)|y_<<5; } }
  int xdot(u64 n){ long long d=(long long)(n*3)-(long long)fs+VDOT; if(d<0) return -1; int l=(int)(d/341), x=(int)(d%341); return (l>=240&&l!=261)?-1:x; } // -1: no drawing
  u16 vnow(u64 n,int&ph){ ph=2; int x=xdot(n); if(!rend()||x<0) return v; ph= x<256||x>=320?0:1; int k= x<256? 2+(x>>3) : x<328?0 : x<336?1:2; u16 r=v; while(k--){ if((r&31)==31) r=(r&~31)^0x400; else r++; } return r; }
  u8 rdbus(u16 q,int ph){ if(q>=0x2000) return ntrd(q&0xFFF); if(MAPPER!=5||!(ctrl&0x20)) return chr(q,1); return chr(q, ph==0?0:ph==1?1:!abm); }
  void at(int l,int d){ ev=(u64)((long long)fs+l*341+d)/3; }
  // [BizHawk] ExROM.cs: the line counter of mapper 5
  void do_ev(){
    switch(evk){
      case 0: hitline(); if(rend()&&ov_at==NEVER){ int o_=ovdot(); if(o_>=0) ov_at=(fs+ln*341+o_)/3; } if(MAPPER==5){ if(!rend()){ inframe=0; line5=0; irq5pend=0; } else if(!inframe){ inframe=1; line5=0; irq5pend=0; } else { line5++; if(line5==irq5l+1){ if(!irq5pend) i5t=ev; irq5pend=1; } } } evk=1; at(ln,256); break;
      case 1: if(rend()){ if((v&0x7000)!=0x7000) v+=0x1000; else { v&=~0x7000; int y_=(v&0x3E0)>>5; if(y_==29){y_=0;v^=0x800;} else if(y_==31) y_=0; else y_++; v=(v&~0x3E0)|y_<<5; } v=(v&~0x41F)|(t&0x41F); if(MAPPER==4) m3clk(); }
        ln++; if(ln<240){ evk=0; at(ln,MAPPER==5?-IR5:0); } else { evk=2; at(241,1); } break;
      case 2: inframe=0; irq5pend=0; line5=0; boundary=1; frame++; vbl=1; if(ctrl&0x80) nmi_at=ev; evk=3; at(261,1); break;
      case 3: if(MAPPER==5&&rend()){ inframe=1; line5=0; irq5pend=0; } vbl=0; hit=0; hit_at=NEVER; ov_at=NEVER; evk=4; at(261,304); break;
      case 4: if(rend()){ v=(v&~0x7BE0)|(t&0x7BE0); v=(v&~0x41F)|(t&0x41F); if(MAPPER==4) m3clk(); } evk=5; at(261,339); break;
      case 5: fs+=341*262; if(odd&&rend()) fs--; odd^=1; ln=0; evk=0; at(0,0); break;
    } }
  void m3clk(){ if(m3cnt==0||m3rel){ m3cnt=m3lat; m3rel=0; } else m3cnt--; if(m3cnt==0&&m3en&&!irq){ irq=1; irqt=(fs+(evk==4?261:ln)*341+IDOT)/3; } }
  // [BizHawk] PPU.run.cs: sprite overflow flag ($2002 bit 5), with the hardware's diagonal scan; returns the dot at which the flag is set on line ln, or -1
  int ovdot(){ int H=(ctrl&0x20)?16:8,cnt=0; for(int i=0;i<256;i+=4) cnt+=(u8)(ln-oam[i])<H&&ln>=oam[i]; if(cnt<8) return -1; int oi=0,si=0,tc=0; u8 rv=0; bool wr_=true; for(int d=64;d<256;d++){ if(oi>=256){ oi=0; wr_=false; } if(!(d&1)){ rv=oam[oi&255]; if((oi&3)==2) rv&=0xE3; } else if(!wr_) return -1; else { bool in=ln>=rv&&ln<rv+H; if(si<8){ if(in&&tc==0){ oi++; tc++; } else if(tc>0&&tc<4){ oi++; tc++; if(tc==4){ si++; if(!in) oi&=0x1FC; tc=0; } } else { oi+=4; oi&=0x1FC; } } else { if(in) return d; oi+=1; if((oi&3)!=0) oi+=4; } } } return -1; }
  void hitline(){ if(hit||(mask&0x18)!=0x18) return; int H=(ctrl&0x20)?16:8, r=ln-(oam[0]+1); if(r<0||r>=H) return; u8 at_=oam[2],tl=oam[1]; if(at_&0x80) r=H-1-r;
    u32 sa= H==16 ? ((tl&1)<<12|(tl&0xFE)<<4|((r&8)<<1)|(r&7)) : (((ctrl&8)?0x1000:0)|tl<<4|r); int s_=chr(sa,1)|chr(sa|8,1); if(!s_) return; int x0=oam[3]; int fy=(v>>12)&7;
    for(int i=0;i<8;i++){ int x_=x0+i; if(x_>254) break; if(x_<8&&(mask&6)!=6) continue; if(!((s_>>((at_&0x40)?i:7-i))&1)) continue; int bx=(v&31)*8+x_+fx; u16 a_=v&~31; if(bx>=256){ bx-=256; a_^=0x400; } u8 nt=ntrd((a_&0xFFF)|bx>>3); u16 p_=((ctrl&0x10)?0x1000:0)|nt<<4|fy;
      if(((chr(p_,0)|chr(p_|8,0))>>(7-(bx&7)))&1){ hit_at=(fs+ln*341+x_+HOFF)/3; return; } } }
  inline void sync(u64 n){ while(ev<=n) do_ev(); if(hit_at<=n){ hit=1; hit_at=NEVER; } }
  int od_line,od_dot;
  // [BizHawk] PPU.run.cs: $2004 read while rendering, step by step
  u8 oamread(u64 n){ long long d=(long long)(n*3)-(long long)fs+ODOT; int l=(int)(d/341), x=(int)(d%341); od_line=l; od_dot=x; if(!rend()||l<0||l>239) return oam[oamaddr]; if(x<=64) return 0xFF; int H=(ctrl&0x20)?16:8; u8 so[36]; memset(so,0xFF,36); int oi=0,si=0,tc=0; u8 rv=0xFF; bool wr_=true; int up=x<256?x:256;
    for(int k=64;k<up;k++){ if(oi>=256){ oi=0; wr_=false; } if(!(k&1)){ rv=oam[oi&255]; if((oi&3)==2) rv&=0xE3; } else if(wr_){ bool in=l>=rv&&l<rv+H; if(tc==0&&si<8) so[si*4]=rv; if(si<8){ if(in&&tc==0){ oi++; tc++; } else if(tc>0&&tc<4){ so[si*4+tc]=rv; oi++; tc++; if(tc==4){ si++; if(!in) oi&=0x1FC; tc=0; } } else { oi+=4; oi&=0x1FC; } } else { if(in&&tc==0){ tc++; oi++; } else if(tc>0&&tc<4){ oi++; tc++; if(tc==4){ if(!in) oi&=0x1FC; tc=0; } } else { oi+=1; if((oi&3)!=0) oi+=4; } rv=so[(si*4)&31]; } } else { rv=so[(si*4)&31]; oi+=4; } }
    if(x<=256) return rv; if(x<=320){ int q=(x-257)>>3,z=(x-257)&7; return so[q*4+(z<3?z:3)]; } return so[0]; }
  static int ODOT;
  u8 sec0;
  u64 dhold; u8 badpoll; u32 polls; u32 falls; static inline void(*LATCH)(Nes&)=nullptr; u64 dt; int dbits; u64 dempty; u16 daddr,dfa; u8 dfb; u8 dfull,dload; static int DPAR,DREL,DLOAD,REREAD; int drate(){ static const u16 R[16]={428,380,340,320,286,254,226,214,190,160,142,128,106,84,72,54}; return R[dreg[0]&15]; }
  void dadv(u64 n){ if(dbits<1||dbits>8) dbits=8; int r=drate(); if(dt+r*64<n){ u64 k=(n-dt)/(r*8); dt+=k*r*8; } while(dt<=n){ dt+=r; if(--dbits==0) dbits=8; } }
  // ---- bus
  u8 db;
  // [BizHawk] APU.cs, NES.Core.cs: sample channel, from here to rd() and in iowr() ($4010, $4014, $4015). Sample fetch: asked for at dmc_next, halts the next read; 3 or 4 cycles by parity (2 inside sprite copying)
  void dmcnext(){ dadv(dmc_next); dload=0; dempty=dt+(u64)(dbits-1)*drate()+DREL; if(dmc_left) dmc_next=dempty; else { dmc_next=NEVER; dmc_on=0; } }
  void dmcgot(){ dmc_left--; if(!dmc_left&&(dreg[0]&0x40)){ dmc_left=dreg[3]*16+1; daddr=0xC000|dreg[2]<<6; } dmcnext(); }
  void dmcf(u64 b){ dfull=1; dfa=daddr; { u32 o=pm[(daddr>>13)&3]; dfb=(o&0x80000000u)?0:PRG[o|(daddr&0x1FFF)]; } if(++daddr==0) daddr=0x8000; dmc_next=b+3; if(dmc_left==1&&!(dreg[0]&0x40)) dhold=b+5; dmcgot(); if(dempty==b+4){ dempty+=8*drate(); if(dmc_on) dmc_next=dempty; } }
  void __attribute__((noinline)) dmcsteal(){ u64 b=dmc_next-dload; cyc=b+((cyc-b)&~1ull)+4; dmcf(cyc-4); } 
  inline u8 rd(u16 a_){ if(__builtin_expect(cyc>=dmc_next,0)){ dmcsteal(); if((a_==0x4016||a_==0x4017)&&REREAD){ u8 r1=iord(a_); int cl=dfa&0x1F; db=dfb; if(cl==(a_&0x1F)){ cyc++; return db=r1; } if(cl==0x16||cl==0x17) iord(0x4000|cl); } } cyc++; if(a_<0x2000) return db=ram[a_&0x7FF]; if(a_>=0x8000){ u32 o=pm[(a_>>13)&3]; return db=(o&0x80000000u)? wram[a_&0x1FFF] : PRG[o|(a_&0x1FFF)]; } if(a_>=0x6000) return (MAPPER==2||MAPPER==4||MAPPER==5)? db : db=wram[a_&0x1FFF]; return db=iord(a_); }
  static int BUSY; static int DMAP,HOFF,NLAT; u64 nmicyc; u32 busy;
  inline void wr(u16 a_,u8 d){ cyc++; db=d; if(a_<0x2000){ if((a_&0x7FF)==BUSY&&!d) busy=(u32)(cyc-nmicyc); ram[a_&0x7FF]=d; return; } if(a_>=0x6000&&a_<0x8000){ wram[a_&0x1FFF]=d; return; } iowr(a_,d); }
  static u8 palidx(u16 a_){ a_&=31; if((a_&0x13)==0x10) a_&=15; return a_; }
  static u32 NOISE; // not 0: every PPU register read made by code running in RAM gives random bits (test: a result must not depend on them)
  u8 iord(u16 a_){ if(NOISE&&a_<0x4000&&lastpc<0x800){ iord0(a_); NOISE^=NOISE<<13; NOISE^=NOISE>>17; NOISE^=NOISE<<5; return NOISE>>9; } return iord0(a_); }
  u8 iord0(u16 a_){ u64 n=cyc-1;
    if(a_>=0x2008&&a_<0x4000){ int q=a_&7; if(q==2||q==4||q==7) iod=1; }
    if(a_<0x4000) switch(a_&7){ case 2: { sync(n); obd(n); obh=n+OBP; u8 r=(vbl<<7)|(hit<<6)|((ov_at<=n)<<5)|(ppudb&31); if(nmi_at!=NEVER&&nmi_at>=n) nmi_at=NEVER; vbl=0; w=0; ppudb=r; return r; }
      case 4: { sync(n); obl=obh=n+OBP; return ppudb=oamread(n); } case 7: { sync(n); obd(n); obl=n+OBP; if((v&0x3FFF)<0x3F00) obh=obl; int ph; u16 q=vnow(n,ph)&0x3FFF; u8 r=rbuf; if(q>=0x3F00) r=pal[palidx(q)]|(ppudb&0xC0); rbuf=rdbus(q,ph); if(ph!=2) vinc(v); else v=(v+((ctrl&4)?32:1))&0x7FFF; return ppudb=r; } default: obd(n); return ppudb; }
    if(a_==0x4015){ return (dmc_left||(dhold&&n<=dhold))?16:0; }
    if(a_==0x4016){ polled=1; u8 r; if(strobe) r=pad>>7; else { r=sh1>>7; sh1=sh1<<1|1; } return ((EXPB?0xE0:db)&0xE0)|r; }
    if(a_==0x4017){ u8 r; if(strobe) r=pad2>>7; else { r=sh2>>7; sh2=sh2<<1|1; } return ((EXPB?0xE0:db)&0xE0)|r; }
    if(MAPPER==5){ if(a_==0x5204){ sync(n); u8 r=(irq5pend?0x80:0)|(inframe?0x40:0); irq5pend=0; return r; } if(a_==0x5205) return mul5a*mul5b; if(a_==0x5206) return (mul5a*mul5b)>>8; if(a_>=0x5C00&&a_<0x6000) return ex5mode>=2? ex[a_&1023] : EXPB? 0xFF : db; }
    return EXPB&&a_>=0x4000? 0xFF : db; }
  // [BizHawk] PPU.cs, PPU.regs.cs: the last value on the bus of the picture chip fades
  static int OBD; static const u64 OBP=1786841; inline void obd(u64 n){ if(!OBD) return; u64 t_=n; while(t_>=obl){ ppudb&=0xE0; obl+=OBP; } while(t_>=obh){ ppudb&=0x1F; obh+=OBP; } }
  void iowr(u16 a_,u8 d){ u64 n=cyc-1;
    if(a_>=0x8000){ mapwr(a_,d); return; }
    if(a_<0x4000){ sync(n); obd(n); ppudb=d; switch(a_&7){
      case 0: { bool was=ctrl&0x80; ctrl=d; t=(t&~0xC00)|(d&3)<<10; if(!was&&(d&0x80)&&vbl) nmi_at=n+1; } break;
      case 1: mask=d; break; case 3: oamaddr=d; break; case 4: oam[oamaddr++]=d; break;
      case 5: if(!w){ fx=d&7; t=(t&~31)|d>>3; } else t=(t&~0x73E0)|(d&7)<<12|(d&0xF8)<<2; w^=1; break;
      case 6: if(!w) t=(t&0xFF)|(d&0x3F)<<8; else { t=(t&0xFF00)|d; v=t; } w^=1; break;
      case 7: { u16 q=v&0x3FFF; if(q>=0x3F00) pal[palidx(q)]=d&0x3F; else if(q>=0x2000) ntwr(q&0xFFF,d); else if(CHRRAM) chrram[q]=d; v=(v+((ctrl&4)?32:1))&0x7FFF; } break; } return; }
    if(a_==0x4014){ { u64 e=cyc+513+((cyc+DMAP)&1); while(dmc_next<e){ u64 b=dmc_next-dload; if(b+4<=e) e+=2; else e=b+4; dmcf(b); } cyc=e; } for(int i=0;i<256;i++) oam[(oamaddr+i)&255]= d<0x20? ram[((d<<8)|i)&0x7FF] : d>=0x60&&d<0x80? wram[((d<<8)|i)&0x1FFF] : 0; return; }
    if(a_==0x4016){ if((d&1)&&!strobe){ polls++; if(dmc_on&&(pad!=ram[0xF3]||pad2!=ram[0xF4])) badpoll=1; } if(strobe&&!(d&1)){ falls++; if(LATCH) LATCH(*this); sh1=pad; sh2=pad2; } strobe=d&1; return; }
    if(a_>=0x4010&&a_<0x4014){ if(a_==0x4010){ dadv(n); dreg[0]=d; if(dempty>n) dempty=dt+(u64)(dbits-1)*drate()+DREL; if(dmc_on&&!dload&&dmc_next>n) dmc_next=dempty; return; } dreg[a_&3]=d; return; }
    if(a_==0x4015){ if(d&16){ if(!dmc_left&&!(dhold&&n<dhold)){ dadv(n); dmc_left=dreg[3]*16+1; daddr=0xC000|dreg[2]<<6; dmc_on=1; u64 em=dfull? dempty:0; if(em>n) dmc_next=em; else { dmc_next=n+DLOAD; dmc_next+=(dmc_next^dt^DREL)&1; dmc_next++; dload=1; } } } else { dmc_next=NEVER; dmc_left=0; dmc_on=0; } return; }
    if(MAPPER==5&&a_>=0x5100){ sync(n); if(a_>=0x5C00){ ex[a_&1023]=d; return; } switch(a_){ case 0x5100: p5mode=d; break; case 0x5101: c5mode=d; break; case 0x5104: ex5mode=d; break; case 0x5105: nt5=d; break; case 0x5106: fillt=d; break; case 0x5107: filla=d; break;
        case 0x5113: case 0x5114: case 0x5115: case 0x5116: case 0x5117: p5r[a_-0x5113]=d; break; case 0x5130: c5hi=d&3; break; case 0x5203: irq5l=d; break; case 0x5204: irq5en=d>>7; break; case 0x5205: mul5a=d; break; case 0x5206: mul5b=d; break;
        default: if(a_>=0x5120&&a_<0x5128){ abm=0; c5s[a_&7]=d|c5hi<<8; } else if(a_>=0x5128&&a_<0x512C){ abm=1; c5b[a_&3]=d|c5hi<<8; } } map(); }
  }
  void mapwr(u16 a_,u8 d){ sync(cyc-1);
    switch(MAPPER){ case 2: m2p=d; break; case 9: if((a_&0xF000)==0xA000) m2p=d&15; else if((a_&0xF000)==0xF000){ for(int i=0;i<4;i++) ntm[i]=(d&1)? i>>1 : i&1; } break;
      case 1: { bool consec= m1last+1==cyc; m1last=cyc; if(consec&&!(d&0x80)) return; if(d&0x80){ m1sh=0;m1n=0;m1ctl|=0xC; break; } m1sh|=(d&1)<<m1n; if(++m1n==5){ switch((a_>>13)&3){ case 0:m1ctl=m1sh;break; case 1:m1c0=m1sh;break; case 2:m1c1=m1sh;break; case 3:m1p=m1sh;break; } m1sh=0;m1n=0; } } break;
      case 4: switch(a_&0xE001){ case 0x8000:m3sel=d;break; case 0x8001:m3r[m3sel&7]=d;break; case 0xA000:m3mir=d;break; case 0xC000:m3lat=d;break; case 0xC001:m3rel=1;m3cnt=0;break; case 0xE000:m3en=0;irq=0;break; case 0xE001:m3en=1;break; } break; }
    map(); }
  void power(u8 fill){ memset((void*)this,0,sizeof *this); memset(ram,fill,2048); p=FI|FU; s=0xFD; m1ctl=0x0C; p5mode=3; for(int i=0;i<5;i++) p5r[i]=0xFF; c5mode=3; smin=255; map(); nmi_at=hit_at=ov_at=dmc_next=NEVER; evk=0; ln=0; fs=0; dt=DT0+(getenv("DT")?atoi(getenv("DT")):0); dbits=8; at(0,0); cyc=6; u8 l=rd(0xFFFC); pc=l|rd(0xFFFD)<<8; }
  void irqgo(){ rd(pc); rd(pc); push(pc>>8); push(pc); push((p&~FB)|FU); p|=FI; u8 l=rd(0xFFFE); pc=l|rd(0xFFFF)<<8; }
  inline u32 romoff(u16 a_){ return pm[(a_>>13)&3]|(a_&0x1FFF); }
  // coverage and alignment, shared per process
  static u8 START[0x80000], OPER[0x80000]; static u8 len(u8 op);
  static int WLO,WHI; static u32 winhits; static u16 winpc; static u32 nearlate;
  static int WPC,WBANK; u32 wrongs; static void (*onwrong)(Nes&); static u32 novel; static void (*onjump)(Nes&,u16 from,u16 to,int kind); static bool LEARN;
  // ipoll, brt: [BizHawk] Execute.cs: an interrupt comes one instruction later after CLI, SEI, PLP and after a taken branch in the same page
  inline void one(){
    if(nmi_at<=cyc-NLAT-brt){ nmi_at=NEVER; brt=0; nmis++; if(WLO>=0&&pc>WLO&&pc<=WHI){ winhits++; winpc=pc; } if(BUSY<0||!ram[BUSY]) nmicyc=cyc; nmi(0xFFFA); ipoll=p; return; }
    if(__builtin_expect(pc==WPC,0)&&(pm[0]>>14)!=(u32)WBANK){ wrongs++; if(onwrong) onwrong(*this); }
    if(((irq&&irqt<=cyc-2-brt)||(irq5pend&&irq5en&&i5t<=cyc-IL5-brt))&&!(ipoll&FI)){ irqgo(); ipoll=FI; brt=0; return; }
    if(__builtin_expect(pc<0x8000,0)) bad(pc<0x2000?T_RAMEXEC:pc>=0x6000?T_WRAMEXEC:T_IOEXEC);
    else { u32 o=romoff(pc); if(!(o&0x80000000u)){ if(LG&&!LG[o]) bad(T_OFF); if(!START[o]){ START[o]=1; novel++; if(OPER[o]) bad(T_MISALIGN); int L=len(PRG[o]); for(int i=1;i<L;i++) OPER[o+i]=1; } } }
    u16 f=pc; u8 op=0; if(pc>=0x8000){ u32 o=romoff(pc); if(!(o&0x80000000u)) op=PRG[o]; } 
    if(op==0&&pc>=0x8000) bad(T_BRK);
    u8 s0=s; u8 i0=p; step(); lastpc=f; ipoll=(op==0x58||op==0x78||op==0x28)? i0:p; brt=((op&0x1F)==0x10&&pc!=(u16)(f+2)&&!((pc^(f+2))&0xFF00));
    if(s<smin) smin=s; if(s>s0&&s0<0x20&&(s-s0)>8&&op!=0x9A) bad(T_STACK);
    if((op==0x6C||op==0x60)&&onjump) onjump(*this,f,pc,op==0x6C);
    if(jam){ bad(T_JAM); cyc++; }
    if(cyc>ev) sync(cyc-1);
  }
  void frame_run(u8 a,u8 b_=0){ pad=a; pad2=b_; boundary=0; polled=0; u64 lim=cyc+200000; while(!boundary&&cyc<lim&&!(trip&~T_MISALIGN)) one(); if(!polled) lag++; }
};
u8 Nes::START[0x80000],Nes::OPER[0x80000]; u32 Nes::novel=0; int Nes::WLO=-1,Nes::WHI=-1; u32 Nes::winhits=0,Nes::nearlate=0; u16 Nes::winpc=0; int Nes::ODOT=4; int Nes::VDOT=getenv("VDOT")?atoi(getenv("VDOT")):3; u32 Nes::NOISE=0; int Nes::IDOT=257,Nes::BUSY=-1,Nes::DMAP=getenv("DMAP")?atoi(getenv("DMAP")):0,Nes::HOFF=-1,Nes::NLAT=getenv("NLAT")?atoi(getenv("NLAT")):1,Nes::DPAR=0,Nes::DREL=getenv("DREL")?atoi(getenv("DREL")):0,Nes::DLOAD=getenv("DLOAD")?atoi(getenv("DLOAD")):2,Nes::OBD=1,Nes::REREAD=1,Nes::WPC=-1,Nes::WBANK=0; void (*Nes::onwrong)(Nes&)=nullptr; void (*Nes::onjump)(Nes&,u16,u16,int)=nullptr; bool Nes::LEARN=true; u8*Nes::LG=nullptr; int Nes::IR5=getenv("IR5")?atoi(getenv("IR5")):1,Nes::IL5=getenv("IL5")?atoi(getenv("IL5")):1;
u8 Nes::len(u8 op){ int lo=op&0x1F; if(op==0x20) return 3; if(op==0x40||op==0x60||op==0) return 1; switch(lo){ case 0x08:case 0x0A:case 0x18:case 0x1A:case 0x12: case 0x02: return (op==0xA2||op==0x82||op==0xC2||op==0xE2)?2:1; case 0x0C:case 0x0D:case 0x0E:case 0x0F:case 0x19:case 0x1B:case 0x1C:case 0x1D:case 0x1E:case 0x1F: return 3; default: return 2; } }
static bool load_rom(const char*fn){ FILE*f=fopen(fn,"rb"); if(!f) return false; u8 h[16]; if(fread(h,1,16,f)!=16||memcmp(h,"NES\x1a",4)){ fclose(f); return false; } PRGN=h[4]*0x4000; CHRN=h[5]*0x2000; CHRRAM=!CHRN; MAPPER=(h[6]>>4)|(h[7]&0xF0); MIRH=!(h[6]&1); bool ok=PRGN<=0x80000&&CHRN<=0x80000&&fread(PRG,1,PRGN,f)==PRGN&&(!CHRN||fread(CHR,1,CHRN,f)==CHRN); fclose(f); return ok; }
