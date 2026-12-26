// Reads rom.bin and prom.bin (mkrom.py) and recordings, and makes the tables of the sound chips' random numbers.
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
#include <stdio.h>
#include <stdlib.h>
static void load_all(const char*dir){ char p[512]; FILE*f;
 snprintf(p,512,"%s/rom.bin",dir); f=fopen(p,"rb"); if(!f||fread(g_rom,1,65536,f)!=65536){ fprintf(stderr,"rom.bin\n"); exit(1);} fclose(f);
 snprintf(p,512,"%s/prom.bin",dir); f=fopen(p,"rb"); if(!f||fread(g_prom,1,256,f)!=256){ fprintf(stderr,"prom.bin\n"); exit(1);} fclose(f);
 u32 l=0x1ffff; for(int i=0;i<0x1ffff;i++){ u32 in8=((l>>8)^(l>>13))&1, in=l&1; l>>=1; l=(l&0xff7f)|(in8<<7); l|=in<<16; g_p17[i]=(l>>8)&0xff; }
 l=0x1ff; for(int i=0;i<0x1ff;i++){ u32 in=(l^(l>>5))&1; l>>=1; l|=in<<8; g_p9[i]=l&0xff; }
}
static u8*load_movie(const char*fn,int*n){ FILE*f=fopen(fn,"r"); if(!f){ perror(fn); exit(1);} char b[64]; int k=0,cap=1<<17; u8*m=malloc(2*cap);
 while(fgets(b,64,f)&&k<cap){ if(b[0]<'0') continue; m[2*k]=b[0]-'0'; char t[2]={b[1],0}; m[2*k+1]=strtol(t,0,16); k++; } fclose(f); *n=k; return m; }
