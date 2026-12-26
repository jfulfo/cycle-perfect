// 6502 (2A03, no decimal mode) core. One bus access per cycle, in the documented order.
// B must provide: u8 rd(u16); void wr(u16,u8); each call is exactly one CPU cycle.
#pragma once
#include <cstdint>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64; typedef int8_t i8;
enum { FC=1, FZ=2, FI=4, FD=8, FB=16, FU=32, FV=64, FN=128 };
struct Regs { u8 a,x,y,s,p,jam; u16 pc; };

template<class B> struct Cpu : Regs {
  // set by step(): true if the instruction was a taken branch without page crossing
  // (interrupts are then polled one cycle earlier than usual)
  u8 early, unst;
  inline B& b(){ return *static_cast<B*>(this); }
  inline u8 rd(u16 a_){ return b().rd(a_); }
  inline void wr(u16 a_,u8 v){ b().wr(a_,v); }
  inline u8 imm(){ return rd(pc++); }
  inline void nz(u8 v){ p=(p&~(FN|FZ))|(v&FN)|(v?0:FZ); }
  inline void push(u8 v){ wr(0x100|s,v); s--; }
  inline u8 pop(){ s++; return rd(0x100|s); }
  // addressing
  inline u16 zp(){ return imm(); }
  inline u16 zpi(u8 i){ u8 z=imm(); rd(z); return (u8)(z+i); }
  inline u16 ab(){ u8 l=imm(); u8 h=imm(); return l|h<<8; }
  inline u16 abi(u8 i,bool always){ u8 l=imm(); u8 h=imm(); u16 e=(l|h<<8)+i;
    u16 w=((l+i)&255)|h<<8; if(always||w!=e) rd(w); return e; }
  inline u16 inx(){ u8 z=imm(); rd(z); z+=x; u8 l=rd(z); u8 h=rd((u8)(z+1)); return l|h<<8; }
  inline u16 iny(bool always){ u8 z=imm(); u8 l=rd(z); u8 h=rd((u8)(z+1)); u16 e=(l|h<<8)+y;
    u16 w=((l+y)&255)|h<<8; if(always||w!=e) rd(w); return e; }
  // alu
  inline void adc(u8 v){ unsigned r=a+v+(p&FC); p=(p&~(FC|FV))|(r>>8)|((~(a^v)&(a^r)&0x80)>>1); a=r; nz(a); }
  inline void sbc(u8 v){ adc(~v); }
  inline void cmp(u8 r,u8 v){ p=(p&~FC)|(r>=v); nz(r-v); }
  inline u8 asl(u8 v){ p=(p&~FC)|(v>>7); v<<=1; nz(v); return v; }
  inline u8 lsr(u8 v){ p=(p&~FC)|(v&1); v>>=1; nz(v); return v; }
  inline u8 rol(u8 v){ u8 c=p&FC; p=(p&~FC)|(v>>7); v=v<<1|c; nz(v); return v; }
  inline u8 ror(u8 v){ u8 c=p&FC; p=(p&~FC)|(v&1); v=v>>1|c<<7; nz(v); return v; }
  inline void bit(u8 v){ p=(p&~(FN|FV|FZ))|(v&0xC0)|((v&a)?0:FZ); }
  inline void branch(bool t){ i8 d=imm(); if(!t) return; rd(pc); u16 n=pc+d;
    if((n^pc)&0xFF00){ rd((pc&0xFF00)|(n&255)); } else early=1; pc=n; }
  void nmi(u16 vec){ rd(pc); rd(pc); push(pc>>8); push(pc); push((p&~FB)|FU); p|=FI; u8 l=rd(vec); pc=l|rd(vec+1)<<8; }
#define RMW(ADDR,OP) { u16 e=ADDR; u8 v=rd(e); wr(e,v); v=OP; wr(e,v); } break;
#define RMX(ADDR,OP,THEN) { u16 e=ADDR; u8 v=rd(e); wr(e,v); v=OP; wr(e,v); THEN; } break;
#define RD8(OP,b0) \
  case b0|0x09: OP(imm()); break;  case b0|0x05: OP(rd(zp())); break; case b0|0x15: OP(rd(zpi(x))); break; \
  case b0|0x0D: OP(rd(ab())); break; case b0|0x1D: OP(rd(abi(x,0))); break; case b0|0x19: OP(rd(abi(y,0))); break; \
  case b0|0x01: OP(rd(inx())); break; case b0|0x11: OP(rd(iny(0))); break;
#define oORA(v) (a|=(v),nz(a))
#define oAND(v) (a&=(v),nz(a))
#define oEOR(v) (a^=(v),nz(a))
#define oADC(v) adc(v)
#define oSBC(v) sbc(v)
#define oCMP(v) cmp(a,v)
#define oLDA(v) (a=(v),nz(a))
#define SH(OP,b0) case b0|0x0A: rd(pc); a=OP(a); break; case b0|0x06: RMW(zp(),OP(v)) case b0|0x16: RMW(zpi(x),OP(v)) \
  case b0|0x0E: RMW(ab(),OP(v)) case b0|0x1E: RMW(abi(x,1),OP(v))
#define ILL(b0,OP,THEN) case b0|0x07: RMX(zp(),OP,THEN) case b0|0x17: RMX(zpi(x),OP,THEN) case b0|0x0F: RMX(ab(),OP,THEN) \
  case b0|0x1F: RMX(abi(x,1),OP,THEN) case b0|0x1B: RMX(abi(y,1),OP,THEN) case b0|0x03: RMX(inx(),OP,THEN) case b0|0x13: RMX(iny(1),OP,THEN)
#define IMP(op,X) case op: rd(pc); X; break;
  inline void step(){
    early=0;
    u8 op=rd(pc++);
    switch(op){
    RD8(oORA,0x00) RD8(oAND,0x20) RD8(oEOR,0x40) RD8(oADC,0x60) RD8(oCMP,0xC0) RD8(oSBC,0xE0)
    case 0xEB: sbc(imm()); break;
    RD8(oLDA,0xA0)
    case 0x85: wr(zp(),a); break; case 0x95: wr(zpi(x),a); break; case 0x8D: wr(ab(),a); break;
    case 0x9D: wr(abi(x,1),a); break; case 0x99: wr(abi(y,1),a); break; case 0x81: wr(inx(),a); break; case 0x91: wr(iny(1),a); break;
    case 0x86: wr(zp(),x); break; case 0x96: wr(zpi(y),x); break; case 0x8E: wr(ab(),x); break;
    case 0x84: wr(zp(),y); break; case 0x94: wr(zpi(x),y); break; case 0x8C: wr(ab(),y); break;
    case 0xA2: x=imm(); nz(x); break; case 0xA6: x=rd(zp()); nz(x); break; case 0xB6: x=rd(zpi(y)); nz(x); break;
    case 0xAE: x=rd(ab()); nz(x); break; case 0xBE: x=rd(abi(y,0)); nz(x); break;
    case 0xA0: y=imm(); nz(y); break; case 0xA4: y=rd(zp()); nz(y); break; case 0xB4: y=rd(zpi(x)); nz(y); break;
    case 0xAC: y=rd(ab()); nz(y); break; case 0xBC: y=rd(abi(x,0)); nz(y); break;
    case 0xE0: cmp(x,imm()); break; case 0xE4: cmp(x,rd(zp())); break; case 0xEC: cmp(x,rd(ab())); break;
    case 0xC0: cmp(y,imm()); break; case 0xC4: cmp(y,rd(zp())); break; case 0xCC: cmp(y,rd(ab())); break;
    case 0x24: bit(rd(zp())); break; case 0x2C: bit(rd(ab())); break;
    SH(asl,0x00) SH(rol,0x20) SH(lsr,0x40) SH(ror,0x60)
    case 0xE6: RMW(zp(),(nz(v+1),v+1)) case 0xF6: RMW(zpi(x),(nz(v+1),v+1)) case 0xEE: RMW(ab(),(nz(v+1),v+1)) case 0xFE: RMW(abi(x,1),(nz(v+1),v+1))
    case 0xC6: RMW(zp(),(nz(v-1),v-1)) case 0xD6: RMW(zpi(x),(nz(v-1),v-1)) case 0xCE: RMW(ab(),(nz(v-1),v-1)) case 0xDE: RMW(abi(x,1),(nz(v-1),v-1))
    IMP(0xAA,x=a;nz(x)) IMP(0xA8,y=a;nz(y)) IMP(0x8A,a=x;nz(a)) IMP(0x98,a=y;nz(a)) IMP(0xBA,x=s;nz(x)) IMP(0x9A,s=x)
    IMP(0xE8,x++;nz(x)) IMP(0xC8,y++;nz(y)) IMP(0xCA,x--;nz(x)) IMP(0x88,y--;nz(y))
    IMP(0x18,p&=~FC) IMP(0x38,p|=FC) IMP(0x58,p&=~FI) IMP(0x78,p|=FI) IMP(0xB8,p&=~FV) IMP(0xD8,p&=~FD) IMP(0xF8,p|=FD)
    case 0xEA: case 0x1A: case 0x3A: case 0x5A: case 0x7A: case 0xDA: case 0xFA: rd(pc); break;
    case 0x80: case 0x82: case 0x89: case 0xC2: case 0xE2: imm(); break;
    case 0x04: case 0x44: case 0x64: rd(zp()); break;
    case 0x14: case 0x34: case 0x54: case 0x74: case 0xD4: case 0xF4: rd(zpi(x)); break;
    case 0x0C: rd(ab()); break;
    case 0x1C: case 0x3C: case 0x5C: case 0x7C: case 0xDC: case 0xFC: rd(abi(x,0)); break;
    case 0x48: rd(pc); push(a); break; case 0x08: rd(pc); push(p|FB|FU); break;
    case 0x68: rd(pc); rd(0x100|s); a=pop(); nz(a); break;
    case 0x28: rd(pc); rd(0x100|s); p=(pop()&~FB)|FU; break;
    case 0x10: branch(!(p&FN)); break; case 0x30: branch(p&FN); break; case 0x50: branch(!(p&FV)); break; case 0x70: branch(p&FV); break;
    case 0x90: branch(!(p&FC)); break; case 0xB0: branch(p&FC); break; case 0xD0: branch(!(p&FZ)); break; case 0xF0: branch(p&FZ); break;
    case 0x4C: pc=ab(); break;
    case 0x6C: { u16 q=ab(); u8 l=rd(q); u8 h=rd((q&0xFF00)|((q+1)&255)); pc=l|h<<8; } break;
    case 0x20: { u8 l=imm(); rd(0x100|s); push(pc>>8); push(pc); u8 h=rd(pc); pc=l|h<<8; } break;
    case 0x60: { rd(pc); rd(0x100|s); u8 l=pop(); u8 h=pop(); pc=l|h<<8; rd(pc); pc++; } break;
    case 0x40: { rd(pc); rd(0x100|s); p=(pop()&~FB)|FU; u8 l=pop(); u8 h=pop(); pc=l|h<<8; } break;
    case 0x00: { rd(pc++); push(pc>>8); push(pc); push(p|FB|FU); p|=FI; u16 vec=b().brkvec(); u8 l=rd(vec); u8 h=rd(vec+1); pc=l|h<<8; } break;
    // undocumented but stable
    case 0xA7: a=x=rd(zp()); nz(a); break; case 0xB7: a=x=rd(zpi(y)); nz(a); break; case 0xAF: a=x=rd(ab()); nz(a); break;
    case 0xBF: a=x=rd(abi(y,0)); nz(a); break; case 0xA3: a=x=rd(inx()); nz(a); break; case 0xB3: a=x=rd(iny(0)); nz(a); break;
    case 0x87: wr(zp(),a&x); break; case 0x97: wr(zpi(y),a&x); break; case 0x8F: wr(ab(),a&x); break; case 0x83: wr(inx(),a&x); break;
    case 0x0B: case 0x2B: a&=imm(); nz(a); p=(p&~FC)|(a>>7); break;
    case 0x4B: a&=imm(); a=lsr(a); break;
    case 0x6B: { a&=imm(); a=(a>>1)|((p&FC)<<7); nz(a); p=(p&~(FC|FV))|((a>>6)&1)|((((a>>6)^(a>>5))&1)<<6); } break;
    case 0xCB: { u8 v=imm(); u8 t=a&x; p=(p&~FC)|(t>=v); x=t-v; nz(x); } break;
    ILL(0x00,asl(v),oORA(v)) ILL(0x20,rol(v),oAND(v)) ILL(0x40,lsr(v),oEOR(v)) ILL(0x60,ror(v),adc(v)) ILL(0xC0,(u8)(v-1),cmp(a,v)) ILL(0xE0,(u8)(v+1),sbc(v))
    // undocumented and unstable on real chips: 'unst' is set
    #define SHX(ADR,I,V) { u8 l=imm(); u8 h=imm(); u16 e=(l|h<<8)+(I); u16 w=((l+(I))&255)|h<<8; rd(w); u8 v=(V)&(u8)(h+1); if((e^w)&0xFF00) e=(e&255)|v<<8; unst=1; wr(e,v); } break;
    case 0x9C: SHX(0,x,y) case 0x9E: SHX(0,y,x) case 0x9F: SHX(0,y,a&x) case 0x9B: s=a&x; SHX(0,y,a&x)
    case 0x93: { u8 z=imm(); u8 l=rd(z); u8 h=rd((u8)(z+1)); u16 e=(l|h<<8)+y; u16 w=((l+y)&255)|h<<8; rd(w); u8 v=a&x&(u8)(h+1); if((e^w)&0xFF00) e=(e&255)|v<<8; unst=1; wr(e,v); } break;
    case 0x8B: { u8 v=imm(); a=x&v; nz(a); unst=1; } break; case 0xAB: { u8 v=imm(); a=x=v; nz(a); unst=1; } break;
    case 0xBB: { u8 v=rd(abi(y,0)); a=x=s=s&v; nz(a); unst=1; } break;
    default: jam=1; pc--; break;
    }
  }
};
