// Values that cannot matter any more are set to fixed ones, so that equal futures have equal keys.
// Each rule is tested by tools/canontest.cpp (random play from the changed and the unchanged state).
#pragma once
#include "key.hpp"
// Rule 2 ($92/$93 of the standing opponent) holds only with freeguard on: with freeguard off switch it off too, or his script stands still and hits vanish.
static int CANON=0x3FFFFFF;
static inline void canon(u8*r){
  if((CANON&(1<<25))&&r[0]==1&&r[0x36]<0x80&&(r[0x36]&15)) r[0x35]=r[0x37]=r[0x39]=r[0x3A]=r[0x3B]=r[0x3C]=0; // also while the clock stands. Place in the opponent's script: he takes a new script ($B112) before the old one is read ($B196); checked for all states of the closure (tools/clos2.cpp, DEAD)
  if(r[0x301]||r[0]!=1) return;                // only while the clock runs
  if((CANON&1)&&r[0x50]==0x01&&r[0x51]<0x80&&r[0x53]>=0x07){ // Mac stands: his breathing is picture only
    r[0x52]=0x1E; r[0x53]=0x16; r[0x15]=0xB0; r[0x56]=r[0x59]=r[0x5B]=0; r[0x7D]=r[0x7E]=r[0x7F]=0; }
  if((CANON&2)&&Rx::idle(r)&&r[0x9A]==0){ // the opponent stands: bobbing is picture only, once the guard may change in any frame (Rx::freeguard)
    r[0x92]=8; r[0x93]=0x16; r[0x9B]=r[0x9D]=r[0x9E]=r[0x9F]=0; r[0x96]=0; }
  if(CANON&4){ r[0xB0]=0x87; r[0xB1]=0xB6; r[0x70]=0x58; r[0x71]=0; }  // places on the screen
  int A=r[0x50]&0x7F; bool dodge=(A>=3&&A<=8)||A==0x0E;
  if((CANON&16)&&!dodge&&A<0x40&&A!=0x0D) r[0x56]=0;      // loop counter of the dodge scripts
  if((CANON&32768)&&(dodge||A==1||A==2||A>=0x10||r[0x50]>=0x80)) r[0x5B]=0;       // star or strong punch: written when a punch starts ($82EC), read only in the punch ($8518)
  if((CANON&32)&&r[0x50]!=0x07) r[0x6A]=0;                 // 'button was let go during the duck': read ($8417) only in action 07, which sets it to 0 in its first picture
  if((CANON&4096)&&r[0x9A]==0) r[0x9B]=0;                 // picture for a repeated script line: read ($C544) only while $9A counts, and set together with it ($C5EE, $C5F5)
  if(CANON&64){ r[0x3B0]=r[0x3B1]=0; }                    // $3B0: Mac's action when he last dodged (or his last punch in a combination); read only at $B3B4, where a combination starts if it is 0E: alarm 9100/9200 in tools/clos2.cpp. $3B1: number of stuns, read at $B2C9 when Mac falls
  if((CANON&256)&&r[0x90]>=0x80){ r[0x92]=r[0x93]=r[0x94]=r[0x95]=r[0x96]=r[0x9A]=0; }
  if((CANON&8192)&&(r[0x90]>=0x80||(r[0x95]<<8|r[0x94])<0x9650)) r[0x9D]=r[0x9E]=r[0x9F]=0; // return place of the opponent's script subroutine: the main scripts never return (hook 16 in relax.hpp is the alarm) // $C46B clears $92-$9A when the new action starts
  if(CANON&512) r[0xBD]=0;                                // read only by the winking patterns (later than 3:00)
  if((CANON&1024)&&(r[0x50]>=0x80||r[0x55]<0x9E)) r[0x7D]=r[0x7E]=r[0x7F]=0; // return address of Mac's script, outside a subroutine
  if((CANON&2048)&&r[0x50]>=0x80){ r[0x52]=r[0x53]=r[0x54]=r[0x55]=0; } // Mac's new action starts at its beginning
  if((CANON&128)&&r[0x90]!=0x01&&r[0xAC]<0x80){ r[0x4FE]=0; r[0x4FF]&=0x7F; } // a guard change on its way is started anew ($C27B) when he stands again
  // (rule 8 was wrong and is gone: $99, 'a punch is thrown', is also used while the opponent acts, $C2F7)
  if(CANON&131072){ for(int i=0xC0;i<=0xC4;i++) r[i]=0; r[0x3C3]=r[0x3C4]=0; } // the count (length, presses needed): written anew in every knockdown picture; tools/supertest2.cpp tests exactly those pictures
  if(CANON&262144) r[0x39E]=0;                            // health after getting up: written at a knockdown ($B43C), read ($84C4) before the clock runs again
  if((CANON&524288)&&r[0xBC]!=0) r[0x328]=r[0x329]=r[0x32A]=0; // recovery from being tired: written anew when Mac gets tired ($846D)
  if(CANON&1048576) r[0x8F]=0;                            // number of Mac's knockdowns in this round, read only at $B2AE (3: the fight is lost). Cleared: he may go on (wider); see kddrop
  if(CANON&(1<<21)) for(int i=0xC5;i<=0xCA;i++) r[i]=0;    // loaded from a table in every knockdown picture of the opponent ($B392), used only in the count
  if(CANON&(1<<22)) r[0x3D2]=0;                            // kind of the last hit: written by every hit before it is read ($8512)
  if(CANON&(1<<23)) r[0x3C1]=r[0x5D2]=0;                   // how hard it is for Mac to get up: used only when he falls (tools/edges.cpp tries both values, 0 and 12)
  if((CANON&(1<<24))&&(r[0x90]&0x7F)!=0x41) for(int i=0x4D0;i<=0x4D3;i++) r[i]=0; // where the opponent walks to: used ($C61E) only in action $41, during counts
  if((CANON&65536)&&r[0x343]==0) r[0x344]=0; // read ($89BE) only while a star is on its way; a star cannot start (alarm at $83E4)
  if(CANON&16384) r[0x3CA]=r[0x3C9]=0; // number of Tyson's knockdowns: used only when he goes down (tools/count3.cpp tries 1 and 2)
}
