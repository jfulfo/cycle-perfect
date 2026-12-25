// The memory in the picture of a knockdown: values that cannot matter in the count or after it are set to 0, so that the count has to be searched less often.
// Tested by tools/kdtest.cpp: whole counts from the changed and the unchanged state, with the same luck and buttons, must end in the same state.
#pragma once
#include "canon.hpp"
static const u64 HSEED=getenv("HASHSEED")?strtoull(getenv("HASHSEED"),0,0):0; // another start value for all 64-bit check numbers: a repeat with it must give the same counts
static int KDC=255+512+1024+2048;
// Bytes that pass through a count: they change nothing in it and are not changed by it. Groups; tools/count3.cpp takes them out and puts them back.
static const std::vector<std::vector<int>> PASS={{0x39,0x3A},{0x4FF},{0x328,0x32A},{0xC5,0xC6,0xC7,0xC8,0xC9,0xCA},{0x8F},{0x6B}};
static int PG=0x3F; // the script start $C5-$CA (group 3) does not pass when the opponent is down
static bool pg(size_t i,int who){ return (PG>>i&1)&&(who||i!=3); }
static void passout(u8*r,const u8*norm,int who){ for(size_t i=0;i<PASS.size();i++) if(pg(i,who)) for(int a:PASS[i]) r[a]=norm[a]; }
static void passin(u8*r,const u8*old,int who){ for(size_t i=0;i<PASS.size();i++) if(pg(i,who)) for(int a:PASS[i]) r[a]=old[a]; }
// Conditions, from the independent check of every rule by the reading agent (tysonmind/LOOPHOLES.md):
//   rule 1 ($D0-$DF): only in the relaxed model, whose hook at $AFBD writes $D0 and $D2-$DB in every picture; not for src/sim.hpp. $E0-$F0: for Tyson; other opponents'
//     clock scripts (entries E2-EF, $B0A0) would use $E3/$E4.
//   rule 128 ($321,$322): only with freehearts on; the game reads them after his knockdown ($8914).
//   rule 512 ($3C9,$3CA): only because tools/edges.cpp tries both rows of the get-up table at each of his knockdowns.
//   rule 64, $99: may still be 1 in the picture in which Mac falls and is read once more at $C2F7; no effect, $C319 leaves while $97 is not 0, and every punch act sets $97 first.
// Mac's third knockdown in the round ends the fight ($B2AE). $3C1 grows by 12 with each of his knockdowns: 02, 0E, 1A.
static bool kddrop(const u8*r,int who){ return who==1&&r[0x3C1]>=0x1A; }
static u64 kdhash(const u8*r,int s,int ph,int who){ static thread_local u8 y[2051]; memcpy(y,r,2048); memset(y+0x100,0,0x200); memset(y+0x700,0,0x100); y[0x18]=y[0x19]=y[0x1E]=0; y[2048]=s; y[2049]=ph; y[2050]=who; u64 h=1469598103934665603ull^HSEED; for(int i=0;i<2051;i++){ h^=y[i]; h*=1099511628211ull; } return h?h:1; }
static inline void kdcanon(u8*r){
  if(KDC&1){ for(int a=0xD0;a<=0xDF;a++) r[a]=0; for(int a=0xE0;a<=0xF0;a++) r[a]=0; if(r[0x50]>=0x80) r[0x15]=0xB0; }      // buttons, scratch, sound
  if((KDC&2)&&r[0x50]>=0x80){ for(int a=0x52;a<=0x59;a++) r[a]=0; r[0x5B]=0; r[0x7D]=r[0x7E]=r[0x7F]=0; r[0x6A]=0; } // Mac's next action starts anew
  if((KDC&4)&&r[0x90]>=0x80){ for(int a=0x92;a<=0x9B;a++) r[a]=0; r[0x9D]=r[0x9E]=r[0x9F]=0; }        // the opponent's next action starts anew
  if((KDC&8)&&r[0x60]==0){ r[0x61]=r[0x63]=r[0x64]=r[0x66]=r[0x67]=0; }                                // no sprite effect is running
  if(KDC&16){ r[0x74]=r[0x75]=r[0x76]=r[0x77]=0; }                                                     // the punch that has landed
  if(KDC&64){ r[0xB4]=r[0x99]=0; }
  if(KDC&128){ r[0x321]=r[0x322]=0; }
  if((KDC&512)&&r[0x398]==0){ r[0x3C9]=8; r[0x3CA]=1; } // the opponent is down: his new health is drawn already ($39E)
  if(KDC&1024) r[0x39]=r[0x3A]=0; // pass through the count (PASS) and are dead after it (rule 1<<25 of canon.hpp, alarm 8500 in tools/count3.cpp), so tools/count3.cpp takes them out anyway
  if((KDC&2048)&&r[0x4A]) r[0x4A]=0xFF; // Tyson's countdown while he is stunned: only 0 or not 0 is asked. Largest value; tools/count3.cpp lets it run out in any earlier picture too
  if((KDC>>16)){ r[(KDC>>16)&0xFFF]=0; } // single byte, for finding a cause
  if(KDC&256){ r[0x39]=0; r[0x3A]=0; }                                                                 // control: this one must fail
}
