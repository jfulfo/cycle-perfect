// Time available on each non-girder screen by level, from the game's own setup code, against the enemy-free
// minimum of 1297 play frames for the rivet screen.
#include "dk.h"
#include "mk226.h"
static M m;
int main(void){ rom_load(); puts("level start(hundreds) frames/hundred time-out-frame (first play frame on which a grounded Jumpman dies)");
  for(int L=5;L<=99;L++){ mk_start(&m,L,5,0,0,0x80); int h=RAMB(&m,0x62B1),p=RAMB(&m,0x62B3); int T=h*p+258; 
    // measure on the ROM with fires removed
    int f=0,lim=T+50; while(RAMB(&m,0x600A)==0x0C&&f<lim){ for(int i=0;i<5;i++) RAMB(&m,0x6400+32*i)=0; RAMB(&m,0x63A0)=0; dk_frame(&m); f++; }
    if(f!=T) printf("  ** level %d measured %d formula %d\n",L,f,T); if(h<20||T<3000) printf("%2d: %2d x %3d -> %d %s\n",L,h,p,T,T+80<1297?"rivet screen: too short for the enemy-free minimum of 1297":""); } }
