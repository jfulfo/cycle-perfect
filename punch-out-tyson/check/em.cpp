#include "em.hpp"
Rom rom;
bool loadrom(const char*f){ FILE*h=fopen(f,"rb"); if(!h)return false; u8 hd[16]; if(fread(hd,1,16,h)!=16)return false;
 rom.prg.resize(hd[4]*16384); rom.chr.resize(hd[5]*8192); size_t n=fread(rom.prg.data(),1,rom.prg.size(),h)+fread(rom.chr.data(),1,rom.chr.size(),h); fclose(h);
 rom.nb=rom.prg.size()/8192; int m=(hd[6]>>4)|(hd[7]&0xf0); if(m!=9) fprintf(stderr,"mapper %d?\n",m); return n==rom.prg.size()+rom.chr.size(); }
void Nes::power(){ Hook*h=hk; memset(this,0,sizeof *this); hk=h; s=0xfd; p=0x24; latch[0]=latch[1]=1; line=0; dot=0;
 pc=peekprg(0xfffc)|peekprg(0xfffd)<<8; for(int i=0;i<8;i++) tick(); }
u8 Nes::chr(u16 A){ int b= A<0x1000? chrb[latch[0]] : chrb[2+latch[1]]; return rom.chr[(b*4096+(A&0xfff))%rom.chr.size()]; }
static inline u16 nt(u8 mirror,u16 a){ a&=0xfff; return mirror? ((a>>1)&0x400)|(a&0x3ff) : a&0x7ff; }
u8 Nes::ppumem(u16 a){ a&=0x3fff; if(a<0x2000){ u8 r=chr(a); u16 k=a&0xff8; if(a<0x1000){ if(k==0xfd8)latch[0]=0; else if(k==0xfe8)latch[0]=1;} else { if(k==0xfd8)latch[1]=0; else if(k==0xfe8)latch[1]=1;} return r;}
 if(a<0x3f00) return vram[nt(mirror,a)]; a&=31; if((a&0x13)==0x10)a&=15; return pal[a]; }
void Nes::ppuw(u16 a,u8 v_){ a&=0x3fff; if(a<0x2000)return; if(a<0x3f00){vram[nt(mirror,a)]=v_;return;} a&=31; if((a&0x13)==0x10)a&=15; pal[a]=v_&63; }
// sprite 0: real tile fetch of this line (with the PxROM latches followed through the whole line)
void Nes::s0calc(){ // called at dot 0 of each visible line
 s0dot=999; bool on=(mask&0x18)!=0; if(!on) return;
 // background tiles of this line. v is the address at line start (already incremented in ppu1).
 u8 bg[272]; u16 vv=v; u16 pt=(ctrl&0x10)<<8; int fy=(vv>>12)&7;
 for(int i=0;i<34;i++){ u8 tl=vram[nt(mirror,vv)]; u16 A=pt+tl*16+fy; u8 lo=ppumem(A), hi=ppumem(A+8);
   if(i<33) for(int b=0;b<8;b++) bg[i*8+b>=272?271:i*8+b]=((lo>>(7-b))&1)|((hi>>(7-b))&1)<<1;
   if((vv&31)==31){vv&=~31;vv^=0x400;} else vv++; }
 // sprites of the next line (fetches move the latches too)
 int h=ctrl&0x20?16:8, n=0;
 int y0=line-1-oam[0];
 if(!s0done && (mask&0x18)==0x18 && y0>=0&&y0<h && line>0){ int r=y0; u8 tl=oam[1],at=oam[2]; if(at&0x80) r=h-1-r; u16 A; if(h==16) A=((tl&1)<<12)+(tl&0xfe)*16+(r&7)+(r&8)*2; else A=((ctrl&8)<<9)+tl*16+r;
   u8 L0=latch[0],L1=latch[1]; u8 lo=chr(A),hi=chr(A+8); latch[0]=L0;latch[1]=L1;
   for(int b=0;b<8;b++){ int sh=at&0x40?b:7-b; if(!(((lo>>sh)&1)|((hi>>sh)&1))) continue; int X=oam[3]+b; if(X>=255) continue; if(X<8&&(mask&6)!=6) continue; if(bg[X+fx]){ s0dot=X+2; break; } } }
 for(int i=0;i<64&&n<8;i++){ int d=line-oam[i*4]; if(d>=0&&d<h){ n++; int r=d; u8 tl=oam[i*4+1]; if(oam[i*4+2]&0x80) r=h-1-r; u16 A; if(h==16) A=((tl&1)<<12)+(tl&0xfe)*16+(r&7)+(r&8)*2; else A=((ctrl&8)<<9)+tl*16+r; ppumem(A);ppumem(A+8);} }
}
void Nes::ppu1(){
 if(line<240){ bool on=mask&0x18;
   if(dot==0) s0calc();
   if(dot==s0dot && !s0done){ stat|=0x40; s0done=true; }
   if(dot==256&&on){ if((v&0x7000)!=0x7000) v+=0x1000; else { v&=~0x7000; int cy=(v>>5)&31; if(cy==29){cy=0;v^=0x800;} else if(cy==31)cy=0; else cy++; v=(v&~0x3e0)|(cy<<5);} }
   if(dot==257&&on) v=(v&~0x41f)|(t&0x41f);
 } else if(line==241&&dot==1){ stat|=0x80; newframe=true; frame++; if(ctrl&0x80) nmipend=true; }
 else if(line==261){ if(dot==1){ stat&=0x1f; s0done=false; } if(mask&0x18){ if(dot==257) v=(v&~0x41f)|(t&0x41f); if(dot==304) v=(v&~0x7be0)|(t&0x7be0); if(dot==339&&odd) dot=340; } }
 if(++dot==341){dot=0; if(++line==262){line=0;odd=!odd;}}
}
u8 Nes::rdr(u16 A){ if(fast&&A<0x4000){ if((A&7)==2){ stat^=0x40; wtog=0; return stat|0x80; } if((A&7)==7) return 0; return 0; }
 if(A<0x4000){ switch(A&7){ case 2:{ u8 r=(stat&0xe0)|(ob&31); stat&=0x7f; wtog=0; if(line==241&&dot<=3) nmipend=false; return ob=r; }
   case 4: return ob=oam[oamaddr];
   case 7:{ u8 r; if((v&0x3fff)>=0x3f00){ r=ppumem(v); rbuf=vram[nt(mirror,v)]; } else { r=rbuf; rbuf=ppumem(v);} v=(v+(ctrl&4?32:1))&0x7fff; return ob=r; } }
   return ob; }
 if(A==0x4016){ joyreads++; if(strobe) return 0x40|(joy>>7); u8 r=joyshift>>7; joyshift=joyshift<<1|1; return 0x40|r; }
 if(A==0x4017) return 0x40; 
 if(A==0x4015) return 0; 
 return 0; }
void Nes::wrr(u16 A,u8 V){ if(fast&&A<0x4000) return; if(fast&&A==0x4014) return;
 if(A<0x4000){ ob=V; switch(A&7){
  case 0: { bool o=ctrl&0x80; ctrl=V; t=(t&~0xc00)|((V&3)<<10); if(!o&&(V&0x80)&&(stat&0x80)) nmipend=true; break; }
  case 1: mask=V; break; case 3: oamaddr=V; break; case 4: oam[oamaddr++]=V; break;
  case 5: if(!wtog){ t=(t&~31)|(V>>3); fx=V&7; } else t=(t&~0x73e0)|((V&7)<<12)|((V&0xf8)<<2); wtog^=1; break;
  case 6: if(!wtog) t=(t&0xff)|((V&0x3f)<<8); else { t=(t&0xff00)|V; v=t; } wtog^=1; break;
  case 7: ppuw(v,V); v=(v+(ctrl&4?32:1))&0x7fff; break; } return; }
 if(A==0x4014){ bool od=cyc&1; tick(); if(od)tick(); for(int i=0;i<256;i++){ u8 q=rd(V<<8|i); tick(); oam[oamaddr++]=q; } return; }
 if(A==0x4016){ strobe=V&1; if(strobe) joyshift=joy; return; }
}
u8 Nes::drd(u16 A){ if(hk&&A<0x2000) hk->rd(A&0x7ff,ipc,true); tick(); if(A>=0x2000&&A<0x4020) return rdr(A); return 0; }
u8 Nes::rd(u16 A){ tick(); if(A<0x2000){ if(hk)hk->rd(A&0x7ff,ipc,false); if(A==0x18&&fast&&luck&&(peekprg(ipc)==0xA5||peekprg(ipc)==0x66)){ u32 h=luck^(ipc*2654435761u)^(ram[(u8)(s+1)|0x100]*40503u); if(ipc>=0xAE00&&ipc<0xAF00) h^=ram[0x100|(u8)(s+2)]*69069u; h^=h>>15; h*=0x2c1b3c6d; h^=h>>12; h*=0x297a2d39; h^=h>>15; return h; } return ram[A&0x7ff]; } if(A>=0x8000) return peekprg(A); if(A>=0x6000) return wram[A-0x6000]; if(A<0x4020) return rdr(A); return 0; }
void Nes::wr(u16 A,u8 V){ tick(); if(A<0x2000){ if(hk)hk->wr(A&0x7ff,V,ipc); ram[A&0x7ff]=V; return; } if(A>=0xA000){ switch(A>>12){ case 0xA: bank=V&15; break; case 0xB: chrb[0]=V&31;break; case 0xC: chrb[1]=V&31;break; case 0xD: chrb[2]=V&31;break; case 0xE: chrb[3]=V&31;break; case 0xF: mirror=V&1;break;} return; } if(A>=0x6000&&A<0x8000){wram[A-0x6000]=V;return;} if(A<0x4020) wrr(A,V); }
void Nes::nmi(){ tick();tick(); wr(0x100|s--,pc>>8); wr(0x100|s--,pc&255); wr(0x100|s--,(p&~0x10)|0x20); p|=4; u8 l=rd(0xfffa); pc=l|rd(0xfffb)<<8; }
#define NZ(r) (p=(p&0x7d)|((r)&0x80)|((r)?0:2))
void Nes::step(){
 if(nmipend){ nmipend=false; ipc=pc; nmi(); return; }
 ipc=pc; u8 op=rd(pc++); u16 A=0; u8 m=0; 
 #define F8() rd(pc++)
 #define IMM A=pc++
 #define ZP A=F8()
 #define ZPX(r) {u8 z=F8(); drd(z); A=(u8)(z+r);}
 #define ABS {A=F8(); A|=F8()<<8;}
 #define ABX(r,w) {u16 b=F8(); b|=F8()<<8; A=b+r; if((w)||((A^b)&0xff00)) drd((b&0xff00)|(A&255));}
 #define INX_ {u8 z=F8(); drd(z); z+=x; A=rd(z); A|=rd((u8)(z+1))<<8;}
 #define INY_(w) {u8 z=F8(); u16 b=rd(z); b|=rd((u8)(z+1))<<8; A=b+y; if((w)||((A^b)&0xff00)) drd((b&0xff00)|(A&255));}
 auto adc=[&](u8 q){ int r=a+q+(p&1); p=(p&0xbe)|(r>255?1:0)|((~(a^q)&(a^r)&0x80)?0x40:0); a=r; NZ(a); };
 auto cmp=[&](u8 r,u8 q){ p=(p&0xfe)|(r>=q?1:0); u8 d=r-q; NZ(d); };
 auto alu=[&](int k,u8 q){ switch(k){case 0:a|=q;NZ(a);break;case 1:a&=q;NZ(a);break;case 2:a^=q;NZ(a);break;case 3:adc(q);break;case 5:a=q;NZ(a);break;case 6:cmp(a,q);break;case 7:adc(~q);break;} };
 auto shf=[&](int k,u8 q)->u8{ u8 c=p&1,r; switch(k){case 0:p=(p&0xfe)|(q>>7);r=q<<1;break;case 1:p=(p&0xfe)|(q>>7);r=q<<1|c;break;case 2:p=(p&0xfe)|(q&1);r=q>>1;break;case 3:p=(p&0xfe)|(q&1);r=q>>1|c<<7;break;case 6:r=q-1;break;default:r=q+1;} NZ(r); return r; };
 int cc=op&3, bb=(op>>2)&7, aa=op>>5;
 if(cc==1){ bool w=aa==4; switch(bb){case 0:INX_;break;case 1:ZP;break;case 2:IMM;break;case 3:ABS;break;case 4:INY_(w);break;case 5:ZPX(x);break;case 6:ABX(y,w);break;case 7:ABX(x,w);break;} if(op==0x89){jam=1;return;} if(w) wr(A,a); else alu(aa,rd(A)); return; }
 if(cc==2&&(bb&1)){ // memory forms
   bool yy=(aa==4||aa==5); u8 r=yy?y:x; switch(bb){case 1:ZP;break;case 3:ABS;break;case 5:ZPX(r);break;case 7: if(op==0x9e){jam=1;return;} ABX(r,aa!=5);break;}
   if(aa==4){wr(A,x);return;} if(aa==5){x=rd(A);NZ(x);return;}
   u8 q=rd(A); tick(); wr(A,shf(aa,q)); return; }
 if((op&0x1f)==0x10){ i64 o=(int8_t)F8(); static const u8 fl[4]={0x80,0x40,1,2}; bool set=(p&fl[op>>6])!=0; if(set==((op>>5)&1)){ tick(); u16 n=pc+o; if((n^pc)&0xff00) tick(); pc=n; } return; }
 switch(op){
 case 0x0a: tick();a=shf(0,a);return; case 0x2a: tick();a=shf(1,a);return; case 0x4a: tick();a=shf(2,a);return; case 0x6a: tick();a=shf(3,a);return;
 case 0x8a: tick();a=x;NZ(a);return; case 0x9a: tick();s=x;return; case 0xaa: tick();x=a;NZ(x);return; case 0xba: tick();x=s;NZ(x);return; case 0xca: tick();x--;NZ(x);return; case 0xea: tick();return;
 case 0x18: tick();p&=~1;return; case 0x38: tick();p|=1;return; case 0x58: tick();p&=~4;return; case 0x78: tick();p|=4;return; case 0x98: tick();a=y;NZ(a);return; case 0xb8: tick();p&=~0x40;return; case 0xd8: tick();p&=~8;return; case 0xf8: tick();p|=8;return;
 case 0x88: tick();y--;NZ(y);return; case 0xa8: tick();y=a;NZ(y);return; case 0xc8: tick();y++;NZ(y);return; case 0xe8: tick();x++;NZ(x);return;
 case 0x08: tick();wr(0x100|s--,p|0x30);return; case 0x28: tick();tick();p=(rd(0x100|++s)&~0x10)|0x20;return; case 0x48: tick();wr(0x100|s--,a);return; case 0x68: tick();tick();a=rd(0x100|++s);NZ(a);return;
 case 0x20: { u16 l=F8(); tick(); wr(0x100|s--,pc>>8); wr(0x100|s--,pc&255); pc=l|F8()<<8; return; }
 case 0x60: { tick();tick(); u16 l=rd(0x100|++s); pc=(l|rd(0x100|++s)<<8)+1; tick(); return; }
 case 0x40: { tick();tick(); p=(rd(0x100|++s)&~0x10)|0x20; u16 l=rd(0x100|++s); pc=l|rd(0x100|++s)<<8; return; }
 case 0x4c: ABS; pc=A; return; case 0x6c: { ABS; u16 l=rd(A); pc=l|rd((A&0xff00)|((A+1)&255))<<8; return; }
 case 0x24: ZP; m=rd(A); p=(p&0x3d)|(m&0xc0)|((a&m)?0:2); return; case 0x2c: ABS; m=rd(A); p=(p&0x3d)|(m&0xc0)|((a&m)?0:2); return;
 case 0x84: ZP; wr(A,y); return; case 0x94: ZPX(x); wr(A,y); return; case 0x8c: ABS; wr(A,y); return;
 case 0xa0: IMM; y=rd(A);NZ(y);return; case 0xa4: ZP; y=rd(A);NZ(y);return; case 0xb4: ZPX(x); y=rd(A);NZ(y);return; case 0xac: ABS; y=rd(A);NZ(y);return; case 0xbc: ABX(x,false); y=rd(A);NZ(y);return;
 case 0xa2: IMM; x=rd(A);NZ(x);return;
 case 0xc0: IMM; cmp(y,rd(A));return; case 0xc4: ZP; cmp(y,rd(A));return; case 0xcc: ABS; cmp(y,rd(A));return;
 case 0xe0: IMM; cmp(x,rd(A));return; case 0xe4: ZP; cmp(x,rd(A));return; case 0xec: ABS; cmp(x,rd(A));return;
 }
 jam=1; fprintf(stderr,"jam op %02X at %04X\n",op,ipc);
}
void Nes::runframe(u8 b){ joy=b; newframe=false; while(!newframe&&!jam) step(); }

bool Nes::ff(u8 b){ joy=b; fast=true; budget=60000; u8 s0=s; nmi(); 
 while(!(s==s0) && budget>0 && !jam) step();
 // main code: run until it is at the wait loop again
 int k=0; while(budget>0&&!jam){ if((pc==0xAF06||pc==0xAF08)&&ram[0x1f]) return true; step(); if(++k>20000) break; }
 return false; }
