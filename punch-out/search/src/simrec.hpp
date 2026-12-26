// Sim with a record: the button bytes $D2-$DB as the reading routine left them and every random decision, in the order the relaxed model (Rx) asks for them.
#pragma once
#include "sim.hpp"
#include "relax.hpp"
struct SimR : Sim { u8 ov[10]; u8 lk[24]; int nl; bool breath=true;
  void rec(int v){ if(nl<24) lk[nl]=v; nl++; }
  void call(){ u8 s0=s; while(s!=(u8)(s0+2)) step(); } // run the routine we are in to its end
  void jsr(){ u8 s0=s; step(); while(s!=s0) step(); }
  bool special(){ int h=Rx::hook[pc]; u8 mask=0; switch(h){
      case 4: call(); memcpy(ov,ram+0xD2,10); return true;
      case 5: mask=0x0F; break; case 6: mask=0x7F; break; case 7: mask=0xFF; break;
      case 8: { if(prg!=7) return false; int ra=ram[0x100|(u8)(s+1)]|ram[0x100|(u8)(s+2)]<<8; if(ra==0x8AE2||ra==0x8B23) return false; /* pictures in the background */ mask=0x0F; break; }
      case 9: if(prg!=11) return false; mask=0x0F; if(breath&&ram[0x50]==1) mask=0; break;
      case 10: case 13: rec(ram[0x18]&7); jsr(); return true;
      case 11: { jsr(); rec((p&FN)?1:0); return true; }
      case 14: rec(ram[0x18]>>5); jsr(); return true;
      default: return false; }
    u8 q=a; call(); if(q>0&&q!=mask&&mask) rec((p&FC)?0:1); return true; }
  bool frame(u8 b){ pad=b; nl=0; u8 s0=s; tog=0x40; nmi(0xFFFA); for(;;){ if(special()) continue; u8 op=0; if(pc>=0xA6D0) op=PRG[0x10000+pc]; step(); ins++; if(op==0x40&&s==s0) break; if(jam||pc<0x8000){ bad=1; badpc=pc; return false; } if(ins>4000000){ bad=2; return false; } }
    ins=0; if(ram[0x1F]==0||pc!=0xAF06){ int k=0; while(!(pc==0xAF06&&ram[0x1F]!=0)){ step(); if(++k>200000||jam){ bad=3; return false; } } } return true; } };
