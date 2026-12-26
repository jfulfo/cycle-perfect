// mkstart MOVIE LEVEL OUT: saves the machine at the first frame of play of LEVEL (struct M) and prints the maze
#include "pm.h"
#define MX 2000000
static u8 b[MX][2];
int main(int c,char**v){ rom_load(); static M m; FILE*f=fopen(v[1],"rb"); int n=fread(b,2,MX,f); int L=atoi(v[2]); pm_reset(&m,0xCD); int st=0; for(int i=0;i<n;i++){ pm_step(&m,b[i][0],b[i][1]); int s=MB(&m,0x4E04); if(s==3&&st!=3&&MB(&m,0x4E00)==3&&MB(&m,0x4E13)+1==L){ FILE*o=fopen(v[3],"wb"); fwrite(&m,sizeof m,1,o); fclose(o); { char q[300]; snprintf(q,300,"%s.mem",v[3]); o=fopen(q,"wb"); fwrite(m.mem,1,0x1000,o); fclose(o); } printf("level %d frame %d\n",L,i);
   for(int l=0x20;l<0x40;l++){ for(int h=0x3f;h>=0x1c;h--){ int a=0x40+((u8)(h-0x20)*32&0x3ff)+(u8)(l-0x20); u8 t=a<0x400?m.mem[a]:0xff; printf("%c",t==0x10?'.':t==0x14?'O':(t&0xC0)==0xC0?'#':t==0x40?' ':'?'); } printf("  %02X\n",l); } printf("pac %02X %02X tile %02X %02X dir %d want %d stop %02X speed %02X%02X%02X%02X\n",MB(&m,0x4D08),MB(&m,0x4D09),MB(&m,0x4D39),MB(&m,0x4D3A),MB(&m,0x4D30),MB(&m,0x4D3C),MB(&m,0x4D9D),MB(&m,0x4D47),MB(&m,0x4D46),MB(&m,0x4D49),MB(&m,0x4D48)); return 0; } st=s; } }
