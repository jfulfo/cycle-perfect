// Own Z80 core (written for this project). Instruction-stepped, exact T-state totals.
// The includer must define: static inline u8 RD(M*,u16); static inline void WR(M*,u16,u8);
// u8 IN(M*,u16); void OUT(M*,u16,u8);  and typedef M (machine) containing 'Z80 z'.
#ifndef Z80_H
#define Z80_H
#include <stdint.h>
#include <string.h>
typedef uint8_t u8; typedef int8_t s8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
typedef union { struct { u8 l,h; } b; u16 w; } RP;
typedef struct {
  RP bc,de,hl,af,ix,iy,sp,pc,wz;
  RP bc2,de2,hl2,af2;
  u8 i,r,iff1,iff2,im,halt,q,ei;
} Z80;
enum { FC=1,FN=2,FP=4,FX=8,FH=16,FY=32,FZ=64,FS=128 };
#endif
