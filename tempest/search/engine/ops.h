// The instructions of the 6502 for run() in core.h, which includes this file more than once.
// Our own code. The behaviour of the hardware (timing, processor, sound chips, vector generator, mathbox, score memory) is written after these files
// of MAME 0.289 (https://github.com/mamedev/mame, tag mame0289), all BSD-3-Clause; the mathbox and the vector generator follow them step by step:
//   atari/tempest.cpp       Brad Oliver, Bernd Wiebelt, Allard van der Bas
//   atari/mathbox.cpp       Eric Smith
//   video/avgdvg.cpp        Mathis Rosenhauer (thanks to Eric Smith, Brad Oliver, Bernd Wiebelt, Aaron Giles, Andrew Caldwell)
//   sound/pokey.cpp         Brad Oliver, Eric Smith, Juergen Buchmueller
//   cpu/m6502               Olivier Galibert
//   machine/er2055.cpp, machine/watchdog.cpp, emu/schedule.cpp, diexec.cpp, ioport.cpp, screen.cpp, video.cpp   Aaron Giles
//   emu/sound.cpp           O. Galibert, Aaron Giles
// The full list, the conditions and the disclaimer are in LICENSE-MAME.txt beside this file and must stay with it.
switch(op){
GRP(g.a|=v; NZ(g.a),0x09,0x05,0x15,0x0d,0x1d,0x19,0x01,0x11)
GRP(g.a&=v; NZ(g.a),0x29,0x25,0x35,0x2d,0x3d,0x39,0x21,0x31)
GRP(g.a^=v; NZ(g.a),0x49,0x45,0x55,0x4d,0x5d,0x59,0x41,0x51)
GRP(adc(&g,v),0x69,0x65,0x75,0x6d,0x7d,0x79,0x61,0x71)
GRP(sbc(&g,v),0xe9,0xe5,0xf5,0xed,0xfd,0xf9,0xe1,0xf1)
GRP(CMPR(g.a,v),0xc9,0xc5,0xd5,0xcd,0xdd,0xd9,0xc1,0xd1)
GRP(g.a=v; NZ(v),0xa9,0xa5,0xb5,0xad,0xbd,0xb9,0xa1,0xb1)
case 0xa2: { u8 v=F1; pc++; c++; g.x=v; NZ(v); } break; case 0xa6: { ZP RZ(v) g.x=v; NZ(v); } break; case 0xb6: { ZPY RZ(v) g.x=v; NZ(v); } break;
case 0xae: { AB RV(v) g.x=v; NZ(v); } break; case 0xbe: { ABI_R(g.y) RV(v) g.x=v; NZ(v); } break;
case 0xa0: { u8 v=F1; pc++; c++; g.y=v; NZ(v); } break; case 0xa4: { ZP RZ(v) g.y=v; NZ(v); } break; case 0xb4: { ZPX RZ(v) g.y=v; NZ(v); } break;
case 0xac: { AB RV(v) g.y=v; NZ(v); } break; case 0xbc: { ABI_R(g.x) RV(v) g.y=v; NZ(v); } break;
case 0xe0: { u8 v=F1; pc++; c++; CMPR(g.x,v); } break; case 0xe4: { ZP RZ(v) CMPR(g.x,v); } break; case 0xec: { AB RV(v) CMPR(g.x,v); } break;
case 0xc0: { u8 v=F1; pc++; c++; CMPR(g.y,v); } break; case 0xc4: { ZP RZ(v) CMPR(g.y,v); } break; case 0xcc: { AB RV(v) CMPR(g.y,v); } break;
case 0x24: { ZP RZ(v) BIT_ } break; case 0x2c: { AB RV(v) BIT_ } break;
case 0x85: { ZP WZ(g.a) } break; case 0x95: { ZPX WZ(g.a) } break; case 0x8d: { AB WV(g.a) } break; case 0x9d: { ABI_W(g.x) WV(g.a) } break;
case 0x99: { ABI_W(g.y) WV(g.a) } break; case 0x81: { IZX WV(g.a) } break; case 0x91: { IZY_W WV(g.a) } break;
case 0x86: { ZP WZ(g.x) } break; case 0x96: { ZPY WZ(g.x) } break; case 0x8e: { AB WV(g.x) } break;
case 0x84: { ZP WZ(g.y) } break; case 0x94: { ZPX WZ(g.y) } break; case 0x8c: { AB WV(g.y) } break;
RMWG(ASL,0x06,0x16,0x0e,0x1e) RMWG(LSR,0x46,0x56,0x4e,0x5e) RMWG(ROL,0x26,0x36,0x2e,0x3e) RMWG(ROR,0x66,0x76,0x6e,0x7e)
RMWG(v++; NZ(v),0xe6,0xf6,0xee,0xfe) RMWG(v--; NZ(v),0xc6,0xd6,0xce,0xde)
case 0x0a: { u8 v=g.a; ASL; g.a=v; c++; } break; case 0x4a: { u8 v=g.a; LSR; g.a=v; c++; } break;
case 0x2a: { u8 v=g.a; ROL; g.a=v; c++; } break; case 0x6a: { u8 v=g.a; ROR; g.a=v; c++; } break;
case 0xaa: g.x=g.a; NZ(g.x); c++; break; case 0x8a: g.a=g.x; NZ(g.a); c++; break;
case 0xa8: g.y=g.a; NZ(g.y); c++; break; case 0x98: g.a=g.y; NZ(g.a); c++; break;
case 0xba: g.x=g.s; NZ(g.x); c++; break; case 0x9a: g.s=g.x; c++; break;
case 0xe8: g.x++; NZ(g.x); c++; break; case 0xca: g.x--; NZ(g.x); c++; break;
case 0xc8: g.y++; NZ(g.y); c++; break; case 0x88: g.y--; NZ(g.y); c++; break;
case 0x18: g.cf=0; c++; break; case 0x38: g.cf=1; c++; break; case 0xb8: g.vf=0; c++; break; case 0xd8: g.df=0; c++; break; case 0xf8: g.df=1; c++; break;
case 0x58: ti=g.i; g.i=0; c++; goto fetched; case 0x78: ti=g.i; g.i=1; c++; goto fetched;
case 0xea: case 0x1a: case 0x3a: case 0x5a: case 0x7a: case 0xda: case 0xfa: c++; break;
case 0x48: c++; PUSH(g.a) break; case 0x08: c++; PUSH(getp(&g)) break;
case 0x68: c+=3; g.s++; g.a=s->ram[0x100|g.s]; NZ(g.a); break;
case 0x28: c+=3; ti=g.i; g.s++; setp(&g,s->ram[0x100|g.s]); goto fetched;
case 0x10: BR(!(g.n&0x80)) case 0x30: BR(g.n&0x80) case 0x50: BR(!g.vf) case 0x70: BR(g.vf)
case 0xb0: BR(g.cf) case 0xd0: BR(g.z) case 0xf0: BR(!g.z)
case 0x90: { int8_t d=F1; pc++; c++; if(!g.cf){ c++; u16 t=pc+d; if((t^pc)&0xff00) c++; pc=t;
#ifdef IDLE
  if(t==0xc7a7 && s->ram[0x53]<9 && c+17<=s->ev){ // main loop waits for the timer: whole rounds of 8 cycles
   u64 k=(s->ev-c-9)/8; c+=8*k; u8 v=s->ram[0x53]; g.a=v; CMPR(v,9); }
#endif
 } } break;
case 0x4c: { u32 a=rd(s,pc,c)|rd(s,(u16)(pc+1),c+1)<<8; pc=a; c+=2; if(pc==0xae1f){ T trap(s,c); } } break;
case 0x6c: { u32 a=rd(s,pc,c)|rd(s,(u16)(pc+1),c+1)<<8; c+=2; T pc=rd(s,a,c)|rd(s,(a&0xff00)|((a+1)&0xff),c+1)<<8; c+=2; } break;
case 0x20: { u8 l=F1; pc++; c+=2; PUSH(pc>>8) PUSH(pc) pc=l|rd(s,pc,c)<<8; c++; } break;
case 0x60: { c+=2; g.s++; u8 l=s->ram[0x100|g.s]; g.s++; pc=l|s->ram[0x100|g.s]<<8; c+=3; pc++; if(pc==0xae1f){ T trap(s,c); } } break;
case 0x40: { c+=2; g.s++; setp(&g,s->ram[0x100|g.s]); g.s++; u8 l=s->ram[0x100|g.s]; g.s++; pc=l|s->ram[0x100|g.s]<<8; c+=3; if(pc==0xae1f){ T trap(s,c); } } break;
case 0x00: { pc++; c++; PUSH(pc>>8) PUSH(pc) PUSH(getp(&g)) c+=2; pc=ROM[0xfffe]|ROM[0xffff]<<8; g.i=1; ti=1; goto fetched; }
default: s->dead=2; pc--; s->pc=pc; s->c=c; s->g=g; return;
}
