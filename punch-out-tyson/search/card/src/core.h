// One frame of the relaxed fight (relax.hpp of the whole-game search, Rx::frame) as a small 6502 interpreter that compiles for the processor and for the graphics card.
// The program is decoded once by the host (src/decode.hpp): 8 bytes for each program byte. The instructions share one path (address, value, sum, target),
// so that threads at different places of the program still work together. Whatever is unusual ends with a code (ODD_*) and is left to the processor.
#pragma once
#ifdef __CUDACC__
#define INL __device__ __forceinline__
typedef unsigned char u8; typedef signed char i8; typedef unsigned short u16; typedef unsigned int u32; typedef unsigned long long u64;
#else
#define INL static inline
#endif
enum { M_NONE, M_DIR, M_ZIX, M_ZIY, M_ABX, M_ABY, M_INX, M_INY };                // address: direct, zero page indexed, absolute indexed, indirect
enum { V_IMM, V_MEM, V_A, V_X, V_Y, V_S };                                       // where the value comes from
enum { L_PASS, L_OR, L_AND, L_EOR, L_ADC, L_SBC, L_CMP, L_BIT, L_ASL, L_ROL, L_LSR, L_ROR, L_INC, L_DEC };
enum { D_NONE, D_A, D_X, D_Y, D_S, D_MEM };
enum { S_NONE, S_BR, S_JMP, S_JMI, S_JSR, S_RTS, S_RTI, S_PHA, S_PHP, S_PLA, S_PLP, S_FLAG, S_ODD, S_RET, S_RETSC, S_PAD, S_PROB, S_BREATH, S_CH8A, S_CH8B, S_CH8C, S_SIGN, S_HEARTS, S_GUARD }; // from S_RET on: the hooks of relax.hpp
enum { ODD_NONE, ODD_OP, ODD_LONG, ODD_FREE, ODD_LUCK, ODD_PLACE };
// Dec.w: mode 0-2, value 3-5, sum 6-9, target 10-12, sets N and Z 13, length 14-15, special 16-20, touches when read (static address) 21, mode of compare/branch 24-31
struct Dec { u32 w, o; };
#define DW(m,v,l,d,nz,len) ((u32)(m)|(v)<<3|(l)<<6|(d)<<10|(nz)<<13|(len)<<14)
struct Run { u32 used, eights, touched, odd, ins, main, guard; }; // guard: $4FF (the posture the opponent plans) was read
// what the buttons $D0,$D2-$D9 look like: see INT in relax.hpp of the whole-game search. b: d2 | d3<<4 | a<<5 | b<<6 | start<<7
struct Pad { u8 d2,d3,a,b,st; };
#ifdef COUNT
extern u32 CNT_op[32],CNT_mode[8]; extern u8 CNT_read[2048],CNT_seen[2048]; extern u32 CNT_rom[0x40000]; /* program bytes: run, and from 0x20000 on read as data */ extern void (*STEPH)(u32 pc,u32 w);
#define SEEPTR(q) { if(!CNT_seen[(q)&0x7FF]) CNT_read[(q)&0x7FF]=1; } /* pointers are reads too */
#else
#define SEEPTR(q)
#endif
INL void frame(u8*R,const Dec*DEC,const u8*ROM,u32 s0,u32 bank0,const Pad&I,u64 lk,u32 nl,Run&o){
  u32 a=1,x=0,y=0,s=s0,N=1,Z=1,C=0,V=0,P0=36,tc=0,tog=0x40,bank=bank0,pc,ins=0,used=0,eights=0,odd=0,gd=0; // flags as in fastrx.hpp: Z holds a value that is 0 when the flag is set
  N=0; R[0x100|s]=0xAF; s=(s-1)&255; R[0x100|s]=0x06; s=(s-1)&255; R[0x100|s]=36; s=(s-1)&255; pc=ROM[0x1FFFA]|ROM[0x1FFFB]<<8;
  u32 plain=0; // 0x20000: the interrupt is over, the main program runs to its wait loop (second half of the table: without hooks)
  for(;;){
    if(plain&&pc==0xAF06&&R[0x1F]) break;
    if(pc<0x8000){ odd=ODD_PLACE; break; } if(ins>3990+(plain>>7)){ odd=ODD_LONG; break; }
    const u32 idx=pc>=0xA000?0x10000+pc:(bank<<13)+(pc-0x8000); Dec d=DEC[plain+idx]; ins++;
#ifdef TYSON
    { const u32 q=d.w>>16&31; if(q>=S_HEARTS){ // two more liberties: then the instruction itself follows
        if(q==S_HEARTS){ if(R[0xBC]==0) d.w=(u32)S_RET<<16; else { if(used>=20){ odd=ODD_LUCK; break; } if(used<nl&&((u32)(lk>>(3*used))&7)){ R[0x323]=0; R[0x324]=1; } used++; d=DEC[0x20000+idx]; } } // the hearts may run out at every loss of hearts
        else { if(R[0x90]==1&&R[0xAC]==1&&R[0x93]>=0x12&&R[0x94]==0x5D&&R[0x95]==0x8D){ if(R[0x4FF]&0x80){ if(used>=20){ odd=ODD_LUCK; break; } R[0x92]= used<nl&&((u32)(lk>>(3*used))&7)?1:9; used++; } else R[0x92]=9; } d=DEC[0x20000+idx]; } } } // while he stands idle his guard may change in every picture
#endif
    const u32 w=d.w;
#ifdef COUNT
    { const u32 at=pc>=0xA000?0x10000+pc:(bank<<13)+(pc-0x8000),h=w>>16&31; const int len= h>=S_RET||h==S_ODD?0:w>>14&3; for(int i=0;i<len;i++) CNT_rom[at+i]++; }
    if(STEPH) STEPH(pc,w);
#endif
    const u32 mode=w&7, sp=w>>16&31; u32 npc=pc+(w>>14&3);
    u32 e=d.o, v;
    if(mode>M_DIR){ const u32 ix=(mode==M_ZIX||mode==M_ABX||mode==M_INX)?((w>>24&1)?y:x):y; // bit 24: zero page indexed by y
      if(mode==M_ZIX){ tc|=(e-0xD0)<10; e=(e+ix)&255; }
      else { u32 b=e; if(mode>=M_INX){ if(mode==M_INX){ tc|=(b-0xD0)<10; b=(b+x)&255; } tc|=((b-0xD0)<10)|((((b+1)&255)-0xD0)<10); SEEPTR(b) SEEPTR((b+1)&255) b=R[b]|R[(b+1)&255]<<8; }
        if(mode==M_INX) e=b; else { e=(b+ix)&0xFFFF; const u32 q=((b+ix)&255)|(b&0xFF00); if((w>>25&1)||q!=e){ tc|=(q-0xD0)<10; if((q&0xE000)==0x2000) { odd=ODD_OP; break; } } } } }
    const u32 vs=w>>3&7;
    if(vs==V_MEM){ tc|=(e-0xD0)<10; gd|=e==0x4FF; if(e<0x2000) v=R[e&0x7FF]; else if(e>=0x8000) v=ROM[e>=0xA000?0x10000+e:(bank<<13)+(e-0x8000)]; else if(e==0x2002){ tog^=0x40; v=tog; } else v=0x40; }
    else v= vs==V_IMM?d.o:vs==V_A?a:vs==V_X?x:vs==V_Y?y:s;
#ifdef COUNT
    if(vs==V_MEM&&e<0x2000&&!CNT_seen[e&0x7FF]) CNT_read[e&0x7FF]=1; if(vs==V_MEM&&e>=0x8000) CNT_rom[0x20000+(e>=0xA000?0x10000+e:(bank<<13)+(e-0x8000))]++;
#endif
    const u32 l=w>>6&15, dst=w>>10&7;
    if(l!=L_PASS){
      if(l<=L_EOR) v= l==L_OR?(a|v):l==L_AND?(a&v):(a^v);
      else if(l<=L_CMP){ const u32 r= l==L_CMP?((w>>26&3)==0?a:(w>>26&3)==1?x:y):a; const u32 q= l==L_ADC?v:v^255; const u32 t=r+q+(l==L_CMP?1:C); if(l!=L_CMP) V=((~(r^q)&(r^t))>>7)&1; C=t>>8; v=t&255; }
      else if(l>=L_INC) v=(v+(l==L_INC?1:255))&255;
      else if(l==L_BIT){ N=v; V=v>>6&1; Z=v&a; }
      else { const u32 in= (l==L_ROL||l==L_ROR)?C:0; if(l<=L_ROL){ C=v>>7; v=(v<<1|in)&255; } else { C=v&1; v=v>>1|in<<7; } } }
    if(w>>13&1) N=Z=v;
    if(dst){ if(dst==D_A) a=v; else if(dst==D_X) x=v; else if(dst==D_Y) y=v; else if(dst==D_S) s=v; else if(e<0x2000){ R[e&0x7FF]=(u8)v;
#ifdef COUNT
        CNT_seen[e&0x7FF]=1;
#endif
      } else if((e>>12)==0xA) bank=v&15; }
    if(sp){
      if(sp==S_BR){ const u32 k=w>>24; const u32 f= (k&3)==0?N>>7&1:(k&3)==1?V:(k&3)==2?C:(Z?0:1); if(f==(k>>2)) npc=d.o; } // o: target
      else if(sp<=S_RTI||sp==S_RET||sp==S_RETSC||sp==S_PAD||sp==S_PROB||sp==S_BREATH){
        if(sp==S_JMP) npc=d.o; else if(sp==S_JSR){ const u32 q=pc+2; R[0x100|s]=q>>8; s=(s-1)&255; R[0x100|s]=q; s=(s-1)&255; npc=d.o; }
        else if(sp==S_JMI){ const u32 h=(e&0xFF00)|((e+1)&255); tc|=((e-0xD0)<10)|((h-0xD0)<10); if(e<0x2000){ SEEPTR(e) SEEPTR(h) npc=R[e&0x7FF]|R[h&0x7FF]<<8; } else if(e>=0xA000) npc=ROM[0x10000+e]|ROM[0x10000+h]<<8; else { odd=ODD_OP; break; } }
        else if(sp==S_RTI){ const u32 f=R[0x100|((s+1)&255)]; npc=R[0x100|((s+2)&255)]|R[0x100|((s+3)&255)]<<8; s=(s+3)&255; P0=(f&~16u&~195u)|32; N=f&128; Z=!(f&2); C=f&1; V=f>>6&1; if(s==s0&&!plain){ o.ins=ins; ins=0; if(R[0x1F]) break; plain=0x20000; } }
        else { // return, also of the hooks
          if(sp==S_RETSC) { for(int i=0;i<7;i++) R[0x3E0+i]=0; }
          else if(sp==S_PAD){ R[0xD0]=I.d2|(I.a?0x80:0)|(I.b?0x40:0)|(I.st?0x10:0); R[0xD2]=I.d2; R[0xD3]=I.d2?(I.d3?0x81:1):0; R[0xD4]=I.a?0x80:0; R[0xD5]=I.a?(I.a==2?1:0x81):0; R[0xD6]=I.b?0x40:0; R[0xD7]=I.b?0x81:0; R[0xD8]=I.st?0x10:0; R[0xD9]=I.st?0x81:0; R[0xDA]=0; R[0xDB]=0; tc=0;
#ifdef HELDTEST
            if(HELD&1) R[0xD5]=1; if(HELD&2) R[0xD7]=1; if(HELD&4) R[0xD9]=1;
#endif
          }
          else if(sp==S_PROB||sp==S_BREATH){ const u32 mask=d.o; if(sp==S_BREATH&&R[0x50]==1) C=1; else { const bool c1=a>0,c0=a!=mask; if(c1&&c0){ if(used>=20){ odd=ODD_LUCK; break; } C= (used<nl?(u32)(lk>>(3*used))&7:0)==0; used++; } else C=c1; } }
          npc=((R[0x100|((s+1)&255)]|R[0x100|((s+2)&255)]<<8)+1)&0xFFFF; s=(s+2)&255; } }
      else if(sp>=S_CH8A){ if(used>=20){ odd=ODD_LUCK; break; } const u32 k=used<nl?(u32)(lk>>(3*used))&7:0; if(sp!=S_SIGN) eights|=1u<<used; used++; if(sp==S_SIGN){ a=k?0x80:0; N=a; Z=k; } else a= sp==S_CH8C?(k<<5)&255:k; npc=pc+3; }
      else if(sp==S_FLAG){ const u32 k=w>>24; if(k<2) C=k; else if(k==2) V=0; else if(k<5) P0=(P0&~4u)|(k==4?4:0); else P0=(P0&~8u)|(k==6?8:0); }
      else if(sp==S_PHA||sp==S_PHP){ R[0x100|s]= sp==S_PHA?a:(P0|(N&128)|(Z?0:2)|C|(V?64:0)|48); s=(s-1)&255; }
      else if(sp==S_PLA||sp==S_PLP){ s=(s+1)&255; const u32 q=R[0x100|s]; if(sp==S_PLA){ a=q; N=Z=q; } else { P0=(q&~16u&~195u)|32; N=q&128; Z=!(q&2); C=q&1; V=q>>6&1; } }
      else { odd=ODD_OP; break; } }
    pc=npc; }
  o.guard=gd; o.used=used; o.eights=eights; o.touched=tc; o.odd=odd; o.main=plain?ins:0; }
