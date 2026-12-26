// table MOVIE(without .in): replays a movie from power-on and prints one line per screen: type, frames, lives, score, difficulty, random bytes
#ifndef FIXED // -DFIXED: fixed-wait model, no sound processor
#define WITH_SND
#endif
#include "dk.h"
#include "movie.h"
int main(int c,char**v){ rom_load(); static M mm,*m=&mm; dk_reset(m,0x80); char fn[300]; sprintf(fn,"%s.in",v[1]); FILE*f=fopen(fn,"rb"); if(!f) return 1; int P[16][3],np=0; sprintf(fn,"%s.poke",v[1]); FILE*p=fopen(fn,"r"); while(p&&fscanf(p,"%d %d %d",&P[np][0],&P[np][1],&P[np][2])==3) np++;
  u8 b[2]; int n=0,last=0,st=0,k=0,riv=8; char hd[200]=""; while(fread(b,1,2,f)==2){ for(int i=0;i<np;i++) if(P[i][0]==n) m->ram[P[i][1]-0x6000]=P[i][2]; m->in0=b[0]; m->in2=b[1]; dk_frame(m); n++; int g=G(m,0x600A);
    if(g==0x0C&&G(m,0x6227)==4&&G(m,0x6290)<riv&&G(m,0x6229)>=22) printf("    frame %d (play frame %d): %d of 8 rivets gone\n",n,n-st,8-G(m,0x6290)); riv=g==0x0C?G(m,0x6290):8;
    if(g==last) continue; if(g==0x0C){ st=n; k++; sprintf(hd,"| %d | %d | %d | %d | %d | %02X%02X%02X | %d | %02x %02x %02x |",k,G(m,0x6229),G(m,0x6227),n,G(m,0x6228),G(m,0x60B4),G(m,0x60B3),G(m,0x60B2),G(m,0x6380),G(m,0x6018),G(m,0x6019),G(m,0x601A)); }
    if(g==0x16&&last==0x0C) printf("%s %d |\n",hd,n-st); if(g==0x0D) printf("%s died after %d |\n",hd,n-st); last=g; }
  if(last==0x0C) printf("%s (movie ends) |\n",hd); printf("frames %d, resets/lag %u\n",n,m->lag); }
