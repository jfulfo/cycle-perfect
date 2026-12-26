// Values that cannot matter any more are set to fixed ones, so that equal futures have equal keys.
// Each rule is tested by tools/canontest.cpp (random play from the changed and the unchanged state).
#pragma once
#include "key.hpp"
static int CANON=0xFFFF&~(2|8|512); // rules 8 and 512 are wrong for other fights than Tyson (tools/canonall.cpp), rule 2 needs Tyson's script
static inline void canon(u8*r){
  if(r[0x301]||r[0]!=1) return;                // only while the clock runs
  if((CANON&1)&&r[0x50]==0x01&&r[0x51]<0x80&&r[0x53]>=0x07){ // Mac stands: his breathing is picture only
    r[0x52]=0x1E; r[0x53]=0x16; r[0x15]=0xB0; r[0x56]=r[0x59]=r[0x5B]=0; r[0x7D]=r[0x7E]=r[0x7F]=0; }
  if((CANON&2)&&0){ // the opponent stands: bobbing is picture only, once the guard may change in any frame (Rx::freeguard)
    r[0x92]=8; r[0x93]=0x16; r[0x9B]=r[0x9D]=r[0x9E]=r[0x9F]=0; r[0x96]=0; }
  if(CANON&4){ r[0xB0]=0x87; r[0xB1]=0xB6; r[0x70]=0x58; r[0x71]=0; }  // places on the screen
  int A=r[0x50]&0x7F; bool dodge=(A>=3&&A<=8)||A==0x0E;
  if((CANON&16)&&!dodge&&A<0x40&&A!=0x0D) r[0x56]=0;      // loop counter of the dodge scripts
  if((CANON&32)&&!dodge&&A<0x40) r[0x6A]=0;               // 'button was let go during the dodge'
  if(CANON&64){ r[0x3B0]=r[0x3B1]=0; }                    // notes about the last dodge
  if((CANON&256)&&r[0x90]>=0x80){ r[0x92]=r[0x93]=r[0x94]=r[0x95]=r[0x96]=r[0x9A]=0; } // $C46B clears $92-$9A when the new action starts
  if(CANON&512) r[0xBD]=0;                                // read only by the winking patterns (later than 3:00)
  if((CANON&1024)&&(r[0x50]>=0x80||r[0x55]<0x9E)) r[0x7D]=r[0x7E]=r[0x7F]=0; // return address of Mac's script, outside a subroutine
  if((CANON&2048)&&r[0x50]>=0x80){ r[0x52]=r[0x53]=r[0x54]=r[0x55]=0; } // Mac's new action starts at its beginning
  if((CANON&128)&&r[0x90]!=0x01&&r[0x90]!=0x81){ r[0x4FE]=0; r[0x4FF]&=0x7F; } // a guard change on its way is started anew ($C27B) when he stands again
  if(CANON&8){ if(r[0x90]!=1) r[0x99]=0; }
}
