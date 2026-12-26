// evx MOVIE LEVEL OUT: the inputs of the event on LEVEL alone: from the first frame of play of LEVEL to 6 frames after the energizer frame whose ghost is eaten next. Refuses inputs with coins.
#include "pm.h"
#define MX 400000
static u8 b[MX][2];
int main(int c,char**v){ rom_load(); static M m; FILE*f=fopen(v[1],"rb"); int n=fread(b,2,MX,f),L=atoi(v[2]),s=0,ev=-1,en=0; fclose(f); pm_reset(&m,0xED); for(int i=0;i<n;i++){ int d=MB(&m,0x4E0E),a=MB(&m,0x4DA6),w=MB(&m,0x4DA4); pm_step(&m,b[i][0],b[i][1]); if(!s){ if(i>600&&MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3&&MB(&m,0x4E13)==L-1) s=i+1; continue; } if(MB(&m,0x4DA4)&&!w&&en==i-1) ev=i-1; if(MB(&m,0x4DA6)&&MB(&m,0x4E0E)==d+1&&(!a||(MB(&m,0x4DCB)|MB(&m,0x4DCC)<<8)>100)) en=i; } if(!s||ev<0){ printf("no event\n"); return 1; } for(int i=s;i<=ev;i++) if((b[i][0]&~15)||b[i][1]){ printf("coins in it\n"); return 1; } f=fopen(v[3],"wb"); fwrite(b+s,2,ev+7-s,f); fclose(f); printf("level %d from entry %d, energizer entry %d (+%d)\n",L,s,ev,ev-s); }
