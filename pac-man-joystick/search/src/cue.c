// cue MOVIE DIP LEVEL A B: place of Pac-Man and of the four ghosts (4D08.., 4D00..) in the frames A..B of the level's play, own emulator
#include "pm.h"
#include <stdlib.h>
static u8 b[400000][2]; int main(int c,char**v){ rom_load(); static M m; FILE*f=fopen(v[1],"rb"); int n=fread(b,2,400000,f),L=atoi(v[3]),A=atoi(v[4]),B=atoi(v[5]),on=0,k=0; pm_reset(&m,strtol(v[2],0,16)); for(int i=0;i<n;i++){ pm_step(&m,b[i][0],b[i][1]); if(!on){ if(i>700&&MB(&m,0x4E13)+1==L&&MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3) on=1,k=0; else continue; } else k++; if(k>=A&&k<=B){ printf("%d stick %X pac %d,%d",k,b[i][0]&15,MB(&m,0x4D08),MB(&m,0x4D09)); for(int g=0;g<4;g++) printf(" | %d,%d",MB(&m,0x4D00+2*g),MB(&m,0x4D01+2*g)); puts(""); } if(k>B) break; } }
