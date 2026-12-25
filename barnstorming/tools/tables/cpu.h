/* 6507/6502 core, documented opcodes only, one bus access per cycle.
   The including file defines: ctx type M, uint8_t rd(M*,uint16_t), void wr(M*,uint16_t,uint8_t).
   M must contain uint8_t A,X,Y,S,P; uint16_t PC; int jam; */
enum {FC=1,FZ=2,FI=4,FD=8,FB=16,FU=32,FV=64,FN=128};
static inline void nz(M*m,uint8_t v){m->P=(m->P&~(FN|FZ))|(v&0x80)|(v?0:FZ);}
static inline uint8_t f8(M*m){return rd(m,m->PC++);}
static void adc(M*m,uint8_t b){
  int c=m->P&FC,a=m->A;
  if(m->P&FD){
    int bin=a+b+c;
    int l=(a&15)+(b&15)+c; if(l>9)l=((l+6)&15)+16;
    int h=(a&0xF0)+(b&0xF0)+l;
    m->P&=~(FN|FV|FZ|FC);
    if(!(bin&255))m->P|=FZ;
    if(h&0x80)m->P|=FN;
    if(~(a^b)&(a^h)&0x80)m->P|=FV;
    if(h>=0xA0)h+=0x60;
    if(h>=0x100)m->P|=FC;
    m->A=h;
  } else {
    int r=a+b+c; m->P&=~(FV|FC);
    if(~(a^b)&(a^r)&0x80)m->P|=FV;
    if(r>255)m->P|=FC;
    m->A=r; nz(m,m->A);
  }
}
static void sbc(M*m,uint8_t b){
  if(m->P&FD){
    int c=m->P&FC,a=m->A; int r=a-b-(c?0:1);
    m->P&=~(FV|FC);
    if((a^b)&(a^r)&0x80)m->P|=FV;
    if(r>=0)m->P|=FC;
    nz(m,(uint8_t)r);
    int l=(a&15)-(b&15)-(c?0:1); if(l<0)l=((l-6)&15)-16;
    int h=(a&0xF0)-(b&0xF0)+l; if(h<0)h-=0x60;
    m->A=h;
  } else adc(m,b^0xFF);
}
static inline void cmp_(M*m,uint8_t r,uint8_t b){m->P=(m->P&~FC)|(r>=b?FC:0);nz(m,r-b);}
static inline uint8_t alu(M*m,int k,uint8_t v){ /* read-modify kinds */
  uint8_t c=m->P&FC,r;
  switch(k){
    case 0:m->P=(m->P&~FC)|(v>>7);r=v<<1;break;
    case 1:m->P=(m->P&~FC)|(v>>7);r=(v<<1)|c;break;
    case 2:m->P=(m->P&~FC)|(v&1);r=v>>1;break;
    case 3:m->P=(m->P&~FC)|(v&1);r=(v>>1)|(c<<7);break;
    case 6:r=v-1;break;
    default:r=v+1;break;
  }
  nz(m,r);return r;
}
/* addressing: returns effective address. w: write or rmw (always does the fix-up read) */
static inline uint16_t a_zp(M*m){return f8(m);}
static inline uint16_t a_zpi(M*m,uint8_t i){uint8_t z=f8(m);rd(m,z);return (uint8_t)(z+i);}
static inline uint16_t a_abs(M*m){uint16_t l=f8(m);return l|(f8(m)<<8);}
static inline uint16_t a_idx(M*m,uint16_t b,uint8_t i,int w){uint16_t e=b+i;if(w||((e^b)&0xFF00))rd(m,(b&0xFF00)|(e&0xFF));return e;}
static inline uint16_t a_izx(M*m){uint8_t z=f8(m);rd(m,z);z+=m->X;uint16_t l=rd(m,z);return l|(rd(m,(uint8_t)(z+1))<<8);}
static inline uint16_t a_izyb(M*m){uint8_t z=f8(m);uint16_t l=rd(m,z);return l|(rd(m,(uint8_t)(z+1))<<8);}
static inline void push(M*m,uint8_t v){wr(m,0x100|m->S--,v);}
static inline uint8_t pull(M*m){return rd(m,0x100|++m->S);}
static void rmw(M*m,int k,uint16_t e){uint8_t v=rd(m,e);wr(m,e,v);wr(m,e,alu(m,k,v));}
static void br(M*m,int t){int8_t o=f8(m);if(t){rd(m,m->PC);uint16_t n=m->PC+o;if((n^m->PC)&0xFF00)rd(m,(m->PC&0xFF00)|(n&0xFF));m->PC=n;}}
static void step(M*m){
  uint8_t op=f8(m);
  int aaa=op>>5,bbb=(op>>2)&7,cc=op&3;uint16_t e;uint8_t v;
  if(cc==1){ /* ORA AND EOR ADC STA LDA CMP SBC */
    int st=aaa==4;
    if(op==0x89){m->jam=1;return;}
    switch(bbb){
      case 0:e=a_izx(m);break; case 1:e=a_zp(m);break;
      case 2:e=m->PC++;break; case 3:e=a_abs(m);break;
      case 4:{uint16_t b=a_izyb(m);e=a_idx(m,b,m->Y,st);break;}
      case 5:e=a_zpi(m,m->X);break;
      case 6:{uint16_t b=a_abs(m);e=a_idx(m,b,m->Y,st);break;}
      default:{uint16_t b=a_abs(m);e=a_idx(m,b,m->X,st);break;}
    }
    if(st){wr(m,e,m->A);return;}
    v=rd(m,e);
    switch(aaa){
      case 0:nz(m,m->A|=v);break;case 1:nz(m,m->A&=v);break;case 2:nz(m,m->A^=v);break;
      case 3:adc(m,v);break;case 5:nz(m,m->A=v);break;case 6:cmp_(m,m->A,v);break;case 7:sbc(m,v);break;}
    return;
  }
  switch(op){
#define RMW(base,k) case base+0x06:rmw(m,k,a_zp(m));break;case base+0x16:rmw(m,k,a_zpi(m,m->X));break;\
  case base+0x0E:rmw(m,k,a_abs(m));break;case base+0x1E:{uint16_t b=a_abs(m);rmw(m,k,a_idx(m,b,m->X,1));break;}
    RMW(0x00,0) RMW(0x20,1) RMW(0x40,2) RMW(0x60,3) RMW(0xC0,6) RMW(0xE0,7)
#define ACC(o,k) case o:rd(m,m->PC);m->A=alu(m,k,m->A);break;
    ACC(0x0A,0) ACC(0x2A,1) ACC(0x4A,2) ACC(0x6A,3)
    case 0x24:e=a_zp(m);goto bit; case 0x2C:e=a_abs(m);
    bit:v=rd(m,e);m->P=(m->P&~(FN|FV|FZ))|(v&0xC0)|((v&m->A)?0:FZ);break;
    case 0xE0:cmp_(m,m->X,f8(m));break;case 0xE4:cmp_(m,m->X,rd(m,a_zp(m)));break;case 0xEC:cmp_(m,m->X,rd(m,a_abs(m)));break;
    case 0xC0:cmp_(m,m->Y,f8(m));break;case 0xC4:cmp_(m,m->Y,rd(m,a_zp(m)));break;case 0xCC:cmp_(m,m->Y,rd(m,a_abs(m)));break;
    case 0xA2:nz(m,m->X=f8(m));break;case 0xA6:nz(m,m->X=rd(m,a_zp(m)));break;case 0xB6:nz(m,m->X=rd(m,a_zpi(m,m->Y)));break;
    case 0xAE:nz(m,m->X=rd(m,a_abs(m)));break;case 0xBE:{uint16_t b=a_abs(m);nz(m,m->X=rd(m,a_idx(m,b,m->Y,0)));break;}
    case 0xA0:nz(m,m->Y=f8(m));break;case 0xA4:nz(m,m->Y=rd(m,a_zp(m)));break;case 0xB4:nz(m,m->Y=rd(m,a_zpi(m,m->X)));break;
    case 0xAC:nz(m,m->Y=rd(m,a_abs(m)));break;case 0xBC:{uint16_t b=a_abs(m);nz(m,m->Y=rd(m,a_idx(m,b,m->X,0)));break;}
    case 0x86:wr(m,a_zp(m),m->X);break;case 0x96:wr(m,a_zpi(m,m->Y),m->X);break;case 0x8E:wr(m,a_abs(m),m->X);break;
    case 0x84:wr(m,a_zp(m),m->Y);break;case 0x94:wr(m,a_zpi(m,m->X),m->Y);break;case 0x8C:wr(m,a_abs(m),m->Y);break;
    case 0x4C:m->PC=a_abs(m);break;
    case 0x6C:e=a_abs(m);{uint16_t l=rd(m,e);m->PC=l|(rd(m,(e&0xFF00)|((e+1)&0xFF))<<8);}break;
    case 0x20:{uint16_t l=f8(m);rd(m,0x100|m->S);push(m,m->PC>>8);push(m,m->PC);m->PC=l|(rd(m,m->PC)<<8);break;}
    case 0x60:rd(m,m->PC);rd(m,0x100|m->S);e=pull(m);e|=pull(m)<<8;rd(m,e);m->PC=e+1;break;
    case 0x40:rd(m,m->PC);rd(m,0x100|m->S);m->P=(pull(m)&~FB)|FU;e=pull(m);e|=pull(m)<<8;m->PC=e;break;
    case 0x00:rd(m,m->PC++);push(m,m->PC>>8);push(m,m->PC);push(m,m->P|FB|FU);m->P|=FI;e=rd(m,0xFFFE);e|=rd(m,0xFFFF)<<8;m->PC=e;break;
    case 0x10:br(m,!(m->P&FN));break;case 0x30:br(m,m->P&FN);break;case 0x50:br(m,!(m->P&FV));break;case 0x70:br(m,m->P&FV);break;
    case 0x90:br(m,!(m->P&FC));break;case 0xB0:br(m,m->P&FC);break;case 0xD0:br(m,!(m->P&FZ));break;case 0xF0:br(m,m->P&FZ);break;
#define IMP(o,x) case o:rd(m,m->PC);x;break;
    IMP(0x18,m->P&=~FC) IMP(0x38,m->P|=FC) IMP(0x58,m->P&=~FI) IMP(0x78,m->P|=FI) IMP(0xB8,m->P&=~FV) IMP(0xD8,m->P&=~FD) IMP(0xF8,m->P|=FD)
    IMP(0xAA,nz(m,m->X=m->A)) IMP(0x8A,nz(m,m->A=m->X)) IMP(0xA8,nz(m,m->Y=m->A)) IMP(0x98,nz(m,m->A=m->Y))
    IMP(0xBA,nz(m,m->X=m->S)) IMP(0x9A,m->S=m->X)
    IMP(0xCA,nz(m,--m->X)) IMP(0x88,nz(m,--m->Y)) IMP(0xE8,nz(m,++m->X)) IMP(0xC8,nz(m,++m->Y)) IMP(0xEA,)
    IMP(0x48,push(m,m->A)) IMP(0x08,push(m,m->P|FB|FU))
    case 0x68:rd(m,m->PC);rd(m,0x100|m->S);nz(m,m->A=pull(m));break;
    case 0x28:rd(m,m->PC);rd(m,0x100|m->S);m->P=(pull(m)&~FB)|FU;break;
    default:m->jam=1;
  }
}
