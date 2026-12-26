// included after RD/WR/IN/OUT and M are defined
#define A z->af.b.h
#define F z->af.b.l
#define B z->bc.b.h
#define C z->bc.b.l
#define D z->de.b.h
#define E z->de.b.l
#define H z->hl.b.h
#define L z->hl.b.l
#define PC z->pc.w
#define SP z->sp.w
#define WZ z->wz.w
static u8 SZP[256], SZ[256];
static void z80_tables(void){ for(int i=0;i<256;i++){int p=__builtin_popcount(i)&1; SZ[i]=(i&(FS|FX|FY))|(i?0:FZ); SZP[i]=SZ[i]|(p?0:FP);} }
static inline u16 rd16(M*m,u16 a){ u8 l=RD(m,a); return l|(RD(m,a+1)<<8); }
static inline void wr16(M*m,u16 a,u16 v){ WR(m,a,v); WR(m,a+1,v>>8); }
static inline void push(M*m,Z80*z,u16 v){ WR(m,--SP,v>>8); WR(m,--SP,v); }
static inline u16 pop(M*m,Z80*z){ u8 l=RD(m,SP++); return l|(RD(m,SP++)<<8); }
#define SETF(v) do{ F=(v); qn=F; }while(0)
#define ALUFN static inline u8 __attribute__((always_inline))
ALUFN f_add(u8 a,u8 v,u8 c,u8*f){ int r=a+v+c; *f=SZ[r&255]|((a^v^r)&FH)|(((a^r)&(v^r)&0x80)?FP:0)|((r>>8)&1); return r; }
ALUFN f_sub(u8 a,u8 v,u8 c,u8*f){ int r=a-v-c; *f=SZ[r&255]|FN|((a^v^r)&FH)|(((a^v)&(a^r)&0x80)?FP:0)|((r>>8)&1); return r; }
static inline void __attribute__((always_inline)) alu(Z80*z,int op,u8 v){ u8 f;
  switch(op){
  case 0: A=f_add(A,v,0,&f); break;
  case 1: A=f_add(A,v,F&1,&f); break;
  case 2: A=f_sub(A,v,0,&f); break;
  case 3: A=f_sub(A,v,F&1,&f); break;
  case 4: A&=v; f=SZP[A]|FH; break;
  case 5: A^=v; f=SZP[A]; break;
  case 6: A|=v; f=SZP[A]; break;
  default: (void)f_sub(A,v,0,&f); f=(f&~(FX|FY))|(v&(FX|FY)); break;
  }
  F=f; }
static inline u8 f_inc(Z80*z,u8 v){ u8 r=v+1; F=(F&FC)|SZ[r]|((r&15)?0:FH)|(r==0x80?FP:0); return r; }
static inline u8 f_dec(Z80*z,u8 v){ u8 r=v-1; F=(F&FC)|SZ[r]|FN|((r&15)==15?FH:0)|(r==0x7f?FP:0); return r; }
static u8 rot(Z80*z,int op,u8 v){ u8 r,c;
  switch(op){
  case 0: c=v>>7; r=(v<<1)|c; break;
  case 1: c=v&1; r=(v>>1)|(c<<7); break;
  case 2: c=v>>7; r=(v<<1)|(F&1); break;
  case 3: c=v&1; r=(v>>1)|(F<<7); break;
  case 4: c=v>>7; r=v<<1; break;
  case 5: c=v&1; r=(v>>1)|(v&0x80); break;
  case 6: c=v>>7; r=(v<<1)|1; break;
  default: c=v&1; r=v>>1; }
  F=SZP[r]|c; return r; }
static inline int cond(Z80*z,int c){ static const u8 msk[4]={FZ,FC,FP,FS}; int t=(F&msk[c>>1])!=0; return t==(c&1); }
static inline u16 add16(Z80*z,u16 a,u16 b){ u32 r=a+b; WZ=a+1; F=(F&(FS|FZ|FP))|(((a^b^r)>>8)&FH)|((r>>16)&1)|((r>>8)&(FX|FY)); return r; }
static void daa(Z80*z){ u8 a=A,corr=0,c=F&FC; if((F&FH)||(a&15)>9) corr=6; if(c||a>0x99){corr|=0x60;c=1;}
  u8 h; if(F&FN){ h=(F&FH)&&(a&15)<6; a-=corr; } else { h=(a&15)>9; a+=corr; }
  F=(F&FN)|SZP[a]|(h?FH:0)|c; A=a; }

// returns T states
static int z80_step(M*m){
  Z80*z=&m->z; int cyc; u8 q=z->q; u8 fold=F; z->q=0; z->ei=0;
  u8 op=RD(m,PC++); z->r=(z->r&0x80)|((z->r+1)&0x7f);
  RP*idx=&z->hl; int pfx=0;
  int qset=1; // set q=F if flags written; determine by op class below
  #define NOQ qset=0
  #define R8(n) (*(u8*[]){&B,&C,&D,&E,&H,&L,0,&A}[n])
again:
  switch(op){
  case 0x00: NOQ; cyc=4; break;
  case 0x01: case 0x11: case 0x21: case 0x31: { u16 v=rd16(m,PC); PC+=2; int k=op>>4; if(k==0)z->bc.w=v; else if(k==1)z->de.w=v; else if(k==2)idx->w=v; else SP=v; NOQ; cyc=10; break; }
  case 0x02: WR(m,z->bc.w,A); z->wz.b.l=C+1; z->wz.b.h=A; NOQ; cyc=7; break;
  case 0x12: WR(m,z->de.w,A); z->wz.b.l=E+1; z->wz.b.h=A; NOQ; cyc=7; break;
  case 0x0A: A=RD(m,z->bc.w); WZ=z->bc.w+1; NOQ; cyc=7; break;
  case 0x1A: A=RD(m,z->de.w); WZ=z->de.w+1; NOQ; cyc=7; break;
  case 0x22: { u16 a=rd16(m,PC); PC+=2; wr16(m,a,idx->w); WZ=a+1; NOQ; cyc=16; break; }
  case 0x2A: { u16 a=rd16(m,PC); PC+=2; idx->w=rd16(m,a); WZ=a+1; NOQ; cyc=16; break; }
  case 0x32: { u16 a=rd16(m,PC); PC+=2; WR(m,a,A); z->wz.b.l=a+1; z->wz.b.h=A; NOQ; cyc=13; break; }
  case 0x3A: { u16 a=rd16(m,PC); PC+=2; A=RD(m,a); WZ=a+1; NOQ; cyc=13; break; }
  case 0x03: z->bc.w++; NOQ; cyc=6; break; case 0x13: z->de.w++; NOQ; cyc=6; break;
  case 0x23: idx->w++; NOQ; cyc=6; break; case 0x33: SP++; NOQ; cyc=6; break;
  case 0x0B: z->bc.w--; NOQ; cyc=6; break; case 0x1B: z->de.w--; NOQ; cyc=6; break;
  case 0x2B: idx->w--; NOQ; cyc=6; break; case 0x3B: SP--; NOQ; cyc=6; break;
  case 0x09: idx->w=add16(z,idx->w,z->bc.w); cyc=11; break;
  case 0x19: idx->w=add16(z,idx->w,z->de.w); cyc=11; break;
  case 0x29: idx->w=add16(z,idx->w,idx->w); cyc=11; break;
  case 0x39: idx->w=add16(z,idx->w,SP); cyc=11; break;
  case 0x04: B=f_inc(z,B); cyc=4; break; case 0x0C: C=f_inc(z,C); cyc=4; break;
  case 0x14: D=f_inc(z,D); cyc=4; break; case 0x1C: E=f_inc(z,E); cyc=4; break;
  case 0x24: idx->b.h=f_inc(z,idx->b.h); cyc=4; break; case 0x2C: idx->b.l=f_inc(z,idx->b.l); cyc=4; break;
  case 0x3C: A=f_inc(z,A); cyc=4; break;
  case 0x05: B=f_dec(z,B); cyc=4; break; case 0x0D: C=f_dec(z,C); cyc=4; break;
  case 0x15: D=f_dec(z,D); cyc=4; break; case 0x1D: E=f_dec(z,E); cyc=4; break;
  case 0x25: idx->b.h=f_dec(z,idx->b.h); cyc=4; break; case 0x2D: idx->b.l=f_dec(z,idx->b.l); cyc=4; break;
  case 0x3D: A=f_dec(z,A); cyc=4; break;
  case 0x34: case 0x35: { u16 a; cyc=11; if(pfx){ a=idx->w+(s8)RD(m,PC++); WZ=a; cyc=19; } else a=z->hl.w; u8 v=RD(m,a); v=(op&1)?f_dec(z,v):f_inc(z,v); WR(m,a,v); break; }
  case 0x06: B=RD(m,PC++); NOQ; cyc=7; break; case 0x0E: C=RD(m,PC++); NOQ; cyc=7; break;
  case 0x16: D=RD(m,PC++); NOQ; cyc=7; break; case 0x1E: E=RD(m,PC++); NOQ; cyc=7; break;
  case 0x26: idx->b.h=RD(m,PC++); NOQ; cyc=7; break; case 0x2E: idx->b.l=RD(m,PC++); NOQ; cyc=7; break;
  case 0x3E: A=RD(m,PC++); NOQ; cyc=7; break;
  case 0x36: { u16 a; cyc=10; if(pfx){ a=idx->w+(s8)RD(m,PC++); WZ=a; cyc=15; } else a=z->hl.w; WR(m,a,RD(m,PC++)); NOQ; break; }
  case 0x07: { u8 c=A>>7; A=(A<<1)|c; F=(F&(FS|FZ|FP))|(A&(FX|FY))|c; cyc=4; break; }
  case 0x0F: { u8 c=A&1; A=(A>>1)|(c<<7); F=(F&(FS|FZ|FP))|(A&(FX|FY))|c; cyc=4; break; }
  case 0x17: { u8 c=A>>7; A=(A<<1)|(F&1); F=(F&(FS|FZ|FP))|(A&(FX|FY))|c; cyc=4; break; }
  case 0x1F: { u8 c=A&1; A=(A>>1)|(F<<7); F=(F&(FS|FZ|FP))|(A&(FX|FY))|c; cyc=4; break; }
  case 0x08: { RP t=z->af; z->af=z->af2; z->af2=t; NOQ; cyc=4; break; }
  case 0x10: { s8 d=RD(m,PC++); if(--B){ PC+=d; WZ=PC; cyc=13; } else cyc=8; NOQ; break; }
  case 0x18: { s8 d=RD(m,PC++); PC+=d; WZ=PC; NOQ; cyc=12; break; }
  case 0x20: case 0x28: case 0x30: case 0x38: { s8 d=RD(m,PC++); if(cond(z,(op>>3)&3)){ PC+=d; WZ=PC; cyc=12; } else cyc=7; NOQ; break; }
  case 0x27: daa(z); cyc=4; break;
  case 0x2F: A=~A; F=(F&(FS|FZ|FP|FC))|FH|FN|(A&(FX|FY)); cyc=4; break;
  case 0x37: F=(F&(FS|FZ|FP))|FC|((((q^F)|A))&(FX|FY)); cyc=4; break;
  case 0x3F: F=(F&(FS|FZ|FP))|((F&FC)?FH:FC)|((((q^F)|A))&(FX|FY)); cyc=4; break;
  case 0x76: z->halt=1; PC--; NOQ; cyc=4; break;
  case 0x40 ... 0x75: case 0x77 ... 0x7F: { int d=(op>>3)&7,s=op&7; NOQ;
    if(s==6){ u16 a; cyc=7; if(pfx){ a=idx->w+(s8)RD(m,PC++); WZ=a; cyc=15; } else a=z->hl.w; u8 v=RD(m,a); R8(d)=v; }
    else if(d==6){ u16 a; cyc=7; if(pfx){ a=idx->w+(s8)RD(m,PC++); WZ=a; cyc=15; } else a=z->hl.w; WR(m,a,R8(s)); }
    else { u8 v= s==4?idx->b.h: s==5?idx->b.l: R8(s); if(d==4) idx->b.h=v; else if(d==5) idx->b.l=v; else R8(d)=v; cyc=4; }
    break; }
  case 0x80 ... 0xBF: { int s=op&7; u8 v; cyc=4;
    if(s==6){ u16 a; cyc=7; if(pfx){ a=idx->w+(s8)RD(m,PC++); WZ=a; cyc=15; } else a=z->hl.w; v=RD(m,a); }
    else v= s==4?idx->b.h: s==5?idx->b.l: R8(s);
    alu(z,(op>>3)&7,v); break; }
  case 0xC6: case 0xCE: case 0xD6: case 0xDE: case 0xE6: case 0xEE: case 0xF6: case 0xFE: alu(z,(op>>3)&7,RD(m,PC++)); cyc=7; break;
  case 0xC0: case 0xC8: case 0xD0: case 0xD8: case 0xE0: case 0xE8: case 0xF0: case 0xF8: if(cond(z,(op>>3)&7)){ PC=pop(m,z); WZ=PC; cyc=11; } else cyc=5; NOQ; break;
  case 0xC9: PC=pop(m,z); WZ=PC; NOQ; cyc=10; break;
  case 0xC1: z->bc.w=pop(m,z); NOQ; cyc=10; break; case 0xD1: z->de.w=pop(m,z); NOQ; cyc=10; break;
  case 0xE1: idx->w=pop(m,z); NOQ; cyc=10; break; case 0xF1: z->af.w=pop(m,z); NOQ; cyc=10; break;
  case 0xC5: push(m,z,z->bc.w); NOQ; cyc=11; break; case 0xD5: push(m,z,z->de.w); NOQ; cyc=11; break;
  case 0xE5: push(m,z,idx->w); NOQ; cyc=11; break; case 0xF5: push(m,z,z->af.w); NOQ; cyc=11; break;
  case 0xC2: case 0xCA: case 0xD2: case 0xDA: case 0xE2: case 0xEA: case 0xF2: case 0xFA: { u16 a=rd16(m,PC); PC+=2; WZ=a; if(cond(z,(op>>3)&7)) PC=a; NOQ; cyc=10; break; }
  case 0xC3: PC=rd16(m,PC); WZ=PC; NOQ; cyc=10; break;
  case 0xC4: case 0xCC: case 0xD4: case 0xDC: case 0xE4: case 0xEC: case 0xF4: case 0xFC: { u16 a=rd16(m,PC); PC+=2; WZ=a; if(cond(z,(op>>3)&7)){ push(m,z,PC); PC=a; cyc=17; } else cyc=10; NOQ; break; }
  case 0xCD: { u16 a=rd16(m,PC); PC+=2; WZ=a; push(m,z,PC); PC=a; NOQ; cyc=17; break; }
  case 0xC7: case 0xCF: case 0xD7: case 0xDF: case 0xE7: case 0xEF: case 0xF7: case 0xFF: push(m,z,PC); PC=op&0x38; WZ=PC; NOQ; cyc=11; break;
  case 0xD3: { u8 n=RD(m,PC++); OUT(m,n|(A<<8),A); z->wz.b.l=n+1; z->wz.b.h=A; NOQ; cyc=11; break; }
  case 0xDB: { u8 n=RD(m,PC++); u16 a=n|(A<<8); A=IN(m,a); WZ=a+1; NOQ; cyc=11; break; }
  case 0xD9: { RP t; t=z->bc;z->bc=z->bc2;z->bc2=t; t=z->de;z->de=z->de2;z->de2=t; t=z->hl;z->hl=z->hl2;z->hl2=t; NOQ; cyc=4; break; }
  case 0xE3: { u16 v=rd16(m,SP); wr16(m,SP,idx->w); idx->w=v; WZ=v; NOQ; cyc=19; break; }
  case 0xE9: PC=idx->w; NOQ; cyc=4; break;
  case 0xEB: { u16 t=z->de.w; z->de.w=z->hl.w; z->hl.w=t; NOQ; cyc=4; break; }
  case 0xF9: SP=idx->w; NOQ; cyc=6; break;
  case 0xF3: z->iff1=z->iff2=0; NOQ; cyc=4; break;
  case 0xFB: z->iff1=z->iff2=1; z->ei=1; NOQ; cyc=4; break;
  case 0xDD: case 0xFD: { q=0; idx= op==0xDD?&z->ix:&z->iy; pfx+=4; op=RD(m,PC++); z->r=(z->r&0x80)|((z->r+1)&0x7f); if(op==0xCB){
      s8 d=RD(m,PC++); u16 a=idx->w+d; WZ=a; op=RD(m,PC++); u8 v=RD(m,a); int k=(op>>3)&7,s=op&7;
      if((op>>6)==1){ u8 t=v&(1<<k); F=(F&FC)|FH|(t?(t&FS):(FZ|FP))|((WZ>>8)&(FX|FY)); cyc=20-4; }
      else { u8 r; if((op>>6)==0) r=rot(z,k,v); else { NOQ; r=(op>>6)==2? v&~(1<<k): v|(1<<k);} WR(m,a,r); if(s!=6) R8(s)=r; cyc=23-4; }
      break; }
    if(op==0xED){ idx=&z->hl; }
    goto again; }
  case 0xCB: { op=RD(m,PC++); z->r=(z->r&0x80)|((z->r+1)&0x7f); int k=(op>>3)&7,s=op&7; u8 v= s==6?RD(m,z->hl.w):R8(s);
      if((op>>6)==1){ u8 t=v&(1<<k); u8 xy= s==6? (WZ>>8):v; F=(F&FC)|FH|(t?(t&FS):(FZ|FP))|(xy&(FX|FY)); cyc= s==6?12:8; break; }
      u8 r; if((op>>6)==0) r=rot(z,k,v); else { NOQ; r=(op>>6)==2? v&~(1<<k): v|(1<<k);} 
      if(s==6){ WR(m,z->hl.w,r); cyc=15; } else { R8(s)=r; cyc=8; } break; }
  case 0xED: { op=RD(m,PC++); z->r=(z->r&0x80)|((z->r+1)&0x7f); int y=(op>>3)&7;
    switch(op){
    case 0x40: case 0x48: case 0x50: case 0x58: case 0x60: case 0x68: case 0x70: case 0x78: { u8 v=IN(m,z->bc.w); WZ=z->bc.w+1; if(y!=6) R8(y)=v; F=(F&FC)|SZP[v]; cyc=12; break; }
    case 0x41: case 0x49: case 0x51: case 0x59: case 0x61: case 0x69: case 0x71: case 0x79: OUT(m,z->bc.w,y==6?0:R8(y)); WZ=z->bc.w+1; NOQ; cyc=12; break;
    case 0x42: case 0x52: case 0x62: case 0x72: case 0x4A: case 0x5A: case 0x6A: case 0x7A: { u16 a=z->hl.w,v= (op>>4)==4?z->bc.w:(op>>4)==5?z->de.w:(op>>4)==6?z->hl.w:SP; WZ=a+1; u32 r;
      if(op&8){ r=a+v+(F&1); F=((r>>8)&(FS|FX|FY))|((r&0xffff)?0:FZ)|(((a^v^r)>>8)&FH)|(((a^r)&(v^r)&0x8000)?FP:0)|((r>>16)&1); }
      else { r=a-v-(F&1); F=((r>>8)&(FS|FX|FY))|((r&0xffff)?0:FZ)|FN|(((a^v^r)>>8)&FH)|(((a^v)&(a^r)&0x8000)?FP:0)|((r>>16)&1); }
      z->hl.w=r; cyc=15; break; }
    case 0x43: case 0x53: case 0x63: case 0x73: { u16 a=rd16(m,PC); PC+=2; WZ=a+1; wr16(m,a,(op>>4)==4?z->bc.w:(op>>4)==5?z->de.w:(op>>4)==6?z->hl.w:SP); NOQ; cyc=20; break; }
    case 0x4B: case 0x5B: case 0x6B: case 0x7B: { u16 a=rd16(m,PC); PC+=2; WZ=a+1; u16 v=rd16(m,a); if((op>>4)==4)z->bc.w=v; else if((op>>4)==5)z->de.w=v; else if((op>>4)==6)z->hl.w=v; else SP=v; NOQ; cyc=20; break; }
    case 0x44: case 0x4C: case 0x54: case 0x5C: case 0x64: case 0x6C: case 0x74: case 0x7C: { u8 f; A=f_sub(0,A,0,&f); F=f; cyc=8; break; }
    case 0x45: case 0x4D: case 0x55: case 0x5D: case 0x65: case 0x6D: case 0x75: case 0x7D: z->iff1=z->iff2; PC=pop(m,z); WZ=PC; NOQ; cyc=14; break;
    case 0x46: case 0x4E: case 0x66: case 0x6E: z->im=0; NOQ; cyc=8; break;
    case 0x56: case 0x76: z->im=1; NOQ; cyc=8; break; case 0x5E: case 0x7E: z->im=2; NOQ; cyc=8; break;
    case 0x47: z->i=A; NOQ; cyc=9; break; case 0x4F: z->r=A; NOQ; cyc=9; break;
    case 0x57: A=z->i; F=(F&FC)|SZ[A]|(z->iff2?FP:0); cyc=9; break; case 0x5F: A=z->r; F=(F&FC)|SZ[A]|(z->iff2?FP:0); cyc=9; break;
    case 0x67: { u8 v=RD(m,z->hl.w); WZ=z->hl.w+1; WR(m,z->hl.w,(v>>4)|(A<<4)); A=(A&0xf0)|(v&15); F=(F&FC)|SZP[A]; cyc=18; break; }
    case 0x6F: { u8 v=RD(m,z->hl.w); WZ=z->hl.w+1; WR(m,z->hl.w,(v<<4)|(A&15)); A=(A&0xf0)|(v>>4); F=(F&FC)|SZP[A]; cyc=18; break; }
    case 0xA0: case 0xA8: case 0xB0: case 0xB8: { u8 v=RD(m,z->hl.w); WR(m,z->de.w,v); int d=(op&8)?-1:1; z->hl.w+=d; z->de.w+=d; z->bc.w--; u8 n=v+A; F=(F&(FS|FZ|FC))|(n&FX)|((n&2)?FY:0)|(z->bc.w?FP:0); cyc=16;
      if((op&0x10)&&z->bc.w){ PC-=2; WZ=PC+1; F=(F&~(FX|FY))|((PC>>8)&(FX|FY)); cyc=21; } break; }
    case 0xA1: case 0xA9: case 0xB1: case 0xB9: { u8 v=RD(m,z->hl.w); int d=(op&8)?-1:1; u8 r=A-v; z->hl.w+=d; WZ+=d; z->bc.w--; u8 h=(A^v^r)&FH; u8 n=r-(h?1:0); F=(F&FC)|FN|(r&FS)|(r?0:FZ)|h|(n&FX)|((n&2)?FY:0)|(z->bc.w?FP:0); cyc=16;
      if((op&0x10)&&z->bc.w&&r){ PC-=2; WZ=PC+1; F=(F&~(FX|FY))|((PC>>8)&(FX|FY)); cyc=21; } break; }
    case 0xA2: case 0xAA: case 0xB2: case 0xBA: { u8 v=IN(m,z->bc.w); int d=(op&8)?-1:1; WZ=z->bc.w+d; WR(m,z->hl.w,v); z->hl.w+=d; B--; u16 k=v+((C+d)&255); F=SZ[B]|((v>>6)&FN)|(k>255?(FH|FC):0)|(SZP[(k&7)^B]&FP); cyc=16; goto iorep;
    case 0xA3: case 0xAB: case 0xB3: case 0xBB: { u8 v=RD(m,z->hl.w); int d=(op&8)?-1:1; B--; OUT(m,z->bc.w,v); z->hl.w+=d; WZ=z->bc.w+d; u16 k=v+L; F=SZ[B]|((v>>6)&FN)|(k>255?(FH|FC):0)|(SZP[(k&7)^B]&FP); cyc=16;
    iorep: if((op&0x10)&&B){ PC-=2; WZ=PC+1; cyc=21; u8 f=F; f=(f&~(FX|FY))|((PC>>8)&(FX|FY)); 
        if(f&FC){ f&=~FH; if(f&FN){ f^=(SZP[(B-1)&7]^FP)&FP; if((B&15)==0) f|=FH; } else { f^=(SZP[(B+1)&7]^FP)&FP; if((B&15)==15) f|=FH; } }
        else f^=(SZP[B&7]^FP)&FP;
        F=f; } } break; }
    default: NOQ; cyc=8; break; }
    break; }
  default: __builtin_unreachable();
  }
  (void)fold;
  if(qset) z->q=F;
  return cyc+pfx;
}
static int z80_nmi(M*m){ Z80*z=&m->z; if(z->halt){z->halt=0;PC++;} z->iff1=0; z->r=(z->r&0x80)|((z->r+1)&0x7f); push(m,z,PC); PC=0x66; WZ=PC; z->q=0; return 11; }
#undef A
#undef F
#undef B
#undef C
#undef D
#undef E
#undef H
#undef L
#undef PC
#undef SP
#undef WZ
