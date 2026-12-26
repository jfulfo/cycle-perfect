// Registers of the processor at the cuts of tools/nhcuts.cpp. usage: nhregs ROM MOVIE CUTS GUESS RULE PARITY    prints picture a x y s p for every cut
// GUESS: states saved along the movie (src/guess.hpp); from the last one before a cut the movie is played on.
#include "guess.hpp"
int main(int c,char**v){ load_rom(v[1]); Nes::findwaits(); FILE*m=fopen(v[2],"rb"),*q=fopen(v[3],"rb"); Nes::brq=atoi(v[5]); Nes::parx=atoi(v[6]); auto g=guesses(v[4],0,1L<<40); static unsigned char r[8+32+2048+2048+32+256]; static Nes n;
  while(fread(r,sizeof r,1,q)==1){ long p; memcpy(&p,r,8); long k=0; for(auto&x:g) if((long)x.k<=p){ k=x.k; memcpy((void*)&n,x.n,sizeof n); } if(!k) return 1; fseek(m,k,SEEK_SET); for(;k<p;k++) n.frame_run(fgetc(m));
    printf("%ld %02X %02X %02X %02X %02X%s\n",p,n.a,n.x,n.y,n.s,n.p,memcmp(r+40,n.ram,2048)?" RAM DIFFERS FROM THE CUT":""); } }
