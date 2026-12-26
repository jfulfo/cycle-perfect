// score at the end of a movie and after n idle frames: DIP=CD local/scorerun MOVIE...
#include "bot.h"
static u8 b[4000000][2];
static long sc(M*m){ long s=0; for(int i=2;i>=0;i--){ int v=MB(m,0x4E80+i); s=s*100+(v>>4)*10+(v&15); } return s; }
int main(int c,char**v){ rom_load(); for(int k=1;k<c;k++){ FILE*f=fopen(v[k],"rb"); if(!f) continue; int n=fread(b,2,4000000,f); fclose(f); static M m; pm_reset(&m,0xED); long a=0; int ch=0; printf("%s:",strrchr(v[k],'/')?strrchr(v[k],'/')+1:v[k]); for(int i=0;i<n;i++){ pm_step(&m,b[i][0],b[i][1]); long s=sc(&m); if(i>n-200&&s!=a) printf(" [%d] %ld",i-n,s); a=s; } printf(" | dsw %02X level %d dots %d\n",m.dsw,MB(&m,0x4E13)+1,MB(&m,0x4E0E)); } }
