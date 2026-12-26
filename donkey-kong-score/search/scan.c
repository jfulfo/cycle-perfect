// scan MOVIE FROM : the stretches in which fires 2 and 4 both stand still on the bottom floor with the timer at 25 (starts for smash and trip)
#include "dk.h"
#include "movie.h"
static int still(M*m,int b){ return (G(m,b)&1)&&((G(m,b+0x19)==2&&G(m,b+0x0D)==0)||G(m,b+0x1C)); }
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); static M m; dk_reset(&m,0x80); u8 b[2]; int n=0,on=0; while(fread(b,1,2,f)==2){ mv_fr(&m,0,b[0],b[1]); n++; int ok=n>=atoi(v[2])&&still(&m,0x6420)&&still(&m,0x6460)&&G(&m,0x642F)>=0xE4&&G(&m,0x646F)>=0xE4&&G(&m,0x62B1)>=25&&G(&m,0x600A)==0xC;
  if(ok!=on||(ok&&n%256==0)) printf("%s %d: D%d timer %d J %02x,%02x fires 1:%d %02x,%02x 2:%02x,%02x 3:%d %02x,%02x 4:%02x,%02x\n",ok?(on?"  still":"from"):"to",n,G(&m,0x6380),G(&m,0x62B1),G(&m,0x6203),G(&m,0x6205),G(&m,0x6400)&1,G(&m,0x6403),G(&m,0x640F),G(&m,0x6423),G(&m,0x642F),G(&m,0x6440)&1,G(&m,0x6443),G(&m,0x644F),G(&m,0x6463),G(&m,0x646F)); on=ok; } }
