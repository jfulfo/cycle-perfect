// The program of the game, decoded for core.h. A[k]: place in the ROM file (128 KB). Hooks as in relax.hpp of the whole-game search.
#pragma once
#include "core.h"
#include <vector>
static std::vector<Dec> decode(const u8*P,const u8*hook){ std::vector<Dec> D(0x40000); struct Q{ int m,v,l,d,nz,len,sp,x; bool on; }; static Q T[256]; for(auto&q:T) q={0,0,0,0,0,1,S_ODD,0,true};
  enum { imm,zp,zpx,zpy,ab,abx,aby,inx,iny }; auto ad=[&](int o,int am,int l,int d,int nz,int store,int val,int cx,bool rmw){ Q q; q.on=true; q.sp=0; q.l=l; q.d=d; q.nz=nz; q.x=cx<<2; q.v= store?val:V_MEM; q.len=2; switch(am){ case imm: q.m=0; q.v=V_IMM; break; case zp: q.m=M_DIR; break; case zpx: q.m=M_ZIX; break; case zpy: q.m=M_ZIX; q.x|=1; break; case ab: q.m=M_DIR; q.len=3; break; case abx: q.m=M_ABX; q.len=3; break; case aby: q.m=M_ABY; q.len=3; break; case inx: q.m=M_INX; break; default: q.m=M_INY; } if(store||rmw) q.x|=2; /* always the extra read */ T[o]=q; };
  auto grp=[&](int b,int l,int d){ int k=l==L_CMP?0:0; ad(b|9,imm,l,d,1,0,0,k,0); ad(b|5,zp,l,d,1,0,0,k,0); ad(b|0x15,zpx,l,d,1,0,0,k,0); ad(b|0xD,ab,l,d,1,0,0,k,0); ad(b|0x1D,abx,l,d,1,0,0,k,0); ad(b|0x19,aby,l,d,1,0,0,k,0); ad(b|1,inx,l,d,1,0,0,k,0); ad(b|0x11,iny,l,d,1,0,0,k,0); };
  grp(0,L_OR,D_A); grp(0x20,L_AND,D_A); grp(0x40,L_EOR,D_A); grp(0x60,L_ADC,D_A); grp(0xA0,L_PASS,D_A); grp(0xC0,L_CMP,0); grp(0xE0,L_SBC,D_A);
  auto st=[&](int o,int am,int val){ ad(o,am,L_PASS,D_MEM,0,1,val,0,0); }; st(0x85,zp,V_A); st(0x95,zpx,V_A); st(0x8D,ab,V_A); st(0x9D,abx,V_A); st(0x99,aby,V_A); st(0x81,inx,V_A); st(0x91,iny,V_A); st(0x86,zp,V_X); st(0x96,zpy,V_X); st(0x8E,ab,V_X); st(0x84,zp,V_Y); st(0x94,zpx,V_Y); st(0x8C,ab,V_Y);
  auto ld=[&](int o,int am,int d){ ad(o,am,L_PASS,d,1,0,0,0,0); }; ld(0xA2,imm,D_X); ld(0xA6,zp,D_X); ld(0xB6,zpy,D_X); ld(0xAE,ab,D_X); ld(0xBE,aby,D_X); ld(0xA0,imm,D_Y); ld(0xA4,zp,D_Y); ld(0xB4,zpx,D_Y); ld(0xAC,ab,D_Y); ld(0xBC,abx,D_Y);
  auto cp=[&](int o,int am,int k){ ad(o,am,L_CMP,0,1,0,0,k,0); }; cp(0xE0,imm,1); cp(0xE4,zp,1); cp(0xEC,ab,1); cp(0xC0,imm,2); cp(0xC4,zp,2); cp(0xCC,ab,2); ad(0x24,zp,L_BIT,0,0,0,0,0,0); ad(0x2C,ab,L_BIT,0,0,0,0,0,0);
  auto im=[&](int o,int v,int l,int d,int nz){ T[o]={0,v,l,d,nz,1,0,0,true}; }; int sh[4]={L_ASL,L_ROL,L_LSR,L_ROR}; for(int i=0;i<4;i++){ int b=i*0x20; im(b|0xA,V_A,sh[i],D_A,1); ad(b|6,zp,sh[i],D_MEM,1,0,0,0,1); ad(b|0x16,zpx,sh[i],D_MEM,1,0,0,0,1); ad(b|0xE,ab,sh[i],D_MEM,1,0,0,0,1); ad(b|0x1E,abx,sh[i],D_MEM,1,0,0,0,1); }
  for(int i=0;i<2;i++){ int b=i?0xE0:0xC0,l=i?L_INC:L_DEC; ad(b|6,zp,l,D_MEM,1,0,0,0,1); ad(b|0x16,zpx,l,D_MEM,1,0,0,0,1); ad(b|0xE,ab,l,D_MEM,1,0,0,0,1); ad(b|0x1E,abx,l,D_MEM,1,0,0,0,1); }
  im(0xAA,V_A,0,D_X,1); im(0xA8,V_A,0,D_Y,1); im(0x8A,V_X,0,D_A,1); im(0x98,V_Y,0,D_A,1); im(0xBA,V_S,0,D_X,1); im(0x9A,V_X,0,D_S,0); im(0xE8,V_X,L_INC,D_X,1); im(0xC8,V_Y,L_INC,D_Y,1); im(0xCA,V_X,L_DEC,D_X,1); im(0x88,V_Y,L_DEC,D_Y,1); im(0xEA,V_A,0,0,0);
  auto sp=[&](int o,int len,int s,int x){ T[o]={0,V_IMM,0,0,0,len,s,x,true}; }; int fl[7]={0x18,0x38,0xB8,0x58,0x78,0xD8,0xF8}; for(int i=0;i<7;i++) sp(fl[i],1,S_FLAG,i);
  int br[8]={0x10,0x30,0x50,0x70,0x90,0xB0,0xD0,0xF0}; for(int i=0;i<8;i++) sp(br[i],2,S_BR,(i>>1)|((i&1)<<2)); sp(0x4C,3,S_JMP,0); sp(0x6C,3,S_JMI,0); sp(0x20,3,S_JSR,0); sp(0x60,1,S_RTS,0); sp(0x40,1,S_RTI,0); sp(0x48,1,S_PHA,0); sp(0x08,1,S_PHP,0); sp(0x68,1,S_PLA,0); sp(0x28,1,S_PLP,0);
  for(int k=0;k<0x20000;k++){ const Q&q=T[P[k]]; const int bank=k>>13; const bool fix=k>=0x1A000; const int pc=fix?k-0x10000:0x8000|(k&0x1FFF); Dec d; d.w=DW(q.m,q.v,q.l,q.d,q.nz,q.len)|(u32)q.sp<<16|(u32)q.x<<24; int b1=k+1<0x20000?P[k+1]:0,b2=k+2<0x20000?P[k+2]:0; d.o= q.len==3?b1|b2<<8:q.len==2?b1:0; if(q.sp==S_BR) d.o=(pc+2+(i8)b1)&0xFFFF;
    if(!fix&&(k&0x1FFF)+q.len>0x2000) d.w=(u32)S_ODD<<16; D[0x20000+k]=d; int h=hook[pc]; u32 s=0,o=0; switch(h){ case 1: s=S_RET; break; case 2: if(bank==8) s=S_RET; break; case 3: if(pc==0xAF8D) s=S_RET; else if(bank==7) s= pc==0x86D0?S_RETSC:S_RET; break; case 4: s=S_PAD; break; case 5: s=S_PROB; o=0x0F; break; case 6: s=S_PROB; o=0x7F; break; case 7: s=S_PROB; o=0xFF; break; case 8: if(bank==7){ s=S_PROB; o=0x0F; } break; case 9: if(bank==11){ s=S_BREATH; o=0x0F; } break; case 10: s=S_CH8A; break; case 11: s=S_SIGN; break; case 13: s=S_CH8B; break; case 14: s=S_CH8C; break; }
#ifdef TYSON
    if(pc==0x843E&&bank==7) s=S_HEARTS; if(pc==0xC4FA) s=S_GUARD;
#endif
    if(s){ d.w=s<<16; d.o=o; } D[k]=d; }
  return D; }
