// levels MOVIE: for every level the frames of play start, last dot, next play start; and a comparison of the memory at the start of play
#include "pm.h"
#define MX 2000000
static u8 b[MX][2]; static u8 first[0x1000];
int main(int c,char**v){ rom_load(); static M m; FILE*f=fopen(v[1],"rb"); int n=fread(b,2,MX,f); pm_reset(&m,0xCD); int ps=0,ld=0,play0=0,st=-1; int verb=c>2;
 int lastfin=0; for(int i=0;i<n+2000;i++){ pm_step(&m,i<n?b[i][0]:0,i<n?b[i][1]:0); int s=MB(&m,0x4E04),L=MB(&m,0x4E13)+1; if(MB(&m,0x4E00)!=3) {st=s;continue;}
  if(verb&&s!=st) printf("   f %d state %02X lvl %d tick %02X %02X %02X\n",i,s,L,MB(&m,0x4C86),MB(&m,0x4C87),MB(&m,0x4C88));
  if(s==3&&st!=3){ if(L==1||L>=21&&L<24||L%16==0||L==20||verb||L<20) printf("L%d play from frame %d (gap from last dot %d) C86..=%02X %02X c84 %02X %02X C4 %02X C0 %02X lives %d mod60 %d\n",L,i,i-lastfin,MB(&m,0x4C86),MB(&m,0x4C87),MB(&m,0x4C84),MB(&m,0x4C85),MB(&m,0x4DC4),MB(&m,0x4DC0),MB(&m,0x4E14),i%60); play0=i;
    if(L==22) memcpy(first,m.mem,0x1000); if(L>22&&L<256&&(L<26||L%32==0)){ printf("  differs from level 22:"); for(int a=0x400*0;a<0x1000;a++) if(first[a]!=m.mem[a]&&(a<0x800||a>=0xC00)) printf(" %04X:%02X/%02X",a+0x4000,first[a],m.mem[a]); printf("  regs? cyc %ld\n",(long)m.cyc);} }
  if(st==3&&s!=3) { if(L<25||L%32==0) printf("   L%d left play at %d state %02X, play lasted %d, dots %d tick %02X\n",L,i,s,i-play0,MB(&m,0x4E0E),MB(&m,0x4C86)); lastfin=i; } st=s; }
 printf("score %d n %d\n",pm_score(&m,0),n); }
