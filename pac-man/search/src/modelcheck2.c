// modelcheck2 LEVEL SECS SEED: random play in the emulator; before every frame of ordinary play the model is loaded once per stretch and then
// run on its own; every byte of 4D00-4DFF (except scratch) , 4E0C-4E12 and the dot map must agree after each frame.
#include "model2.h"
#include <time.h>
static u32 rs=1; static u32 rnd(void){ rs^=rs<<13; rs^=rs>>17; rs^=rs<<5; return rs; }
int main(int c,char**v){ int L=atoi(v[1]),secs=atoi(v[2]); rs=atoi(v[3])*7919+1; rom_load(); M m; pm_reset(&m,0xC9); for(int i=0;i<600;i++) pm_step(&m,0,0); for(int i=0;i<8;i++) pm_step(&m,COIN1,0); for(int i=0;i<30;i++) pm_step(&m,0,0); for(int i=0;i<8;i++) pm_step(&m,0,START1);
  while(!(MB(&m,0x4E04)==3&&MB(&m,0x4E13)==L-1)) pm_step(&m,MB(&m,0x4E04)==3?RACK:0,0); M b=m; G g; int on=0; long fr=0,st=0,bad=0,longest=0,run=0,deaths=0,dead_ok=0,fruits=0,en=0; int d=J_L; time_t t0=time(0);
  static u8 ign[256]; for(int a=0;a<256;a++) ign[a]=(a>=0x3b&&a<=0x3b)||(a>=0x3d&&a<=0x45)||a==0xc7||a==0xc8||a==0xb5||a==0xce||a==0xcf; long warm=0,eaten=0; int me=0;
  while((fr&1023)||time(0)-t0<secs){ fr++; if(MB(&m,0x4E00)!=3||fr%60000==0){ m=b; on=0; warm=0; }
    int play=MB(&m,0x4E04)==3&&!MB(&m,0x4DA5)&&MB(&m,0x4E0E)!=0xf4; warm=play?warm+1:0; if(!on&&MB(&m,0x4DA4)) play=0; if(!play||warm<4) on=0; else if(!on){ g_load(&g,&m); on=1; st++; run=0; }
    if(rnd()%9==0) d=rnd()%12?1<<(rnd()&3):rnd()&15; int j=d; EV ev; int r=on?gframe(&g,j,&ev):0; pm_step(&m,j,0); if(!on) continue; run++; if(run>longest) longest=run;
    if(r==DEAD){ deaths++; if(MB(&m,0x4DA5)) dead_ok++; else { bad++; printf("model dead, game not\n"); } on=0; continue; } if(MB(&m,0x4DA5)){ bad++; printf("game dead, model not, run %ld\n",run); on=0; continue; }
    if(ev.fruit) fruits++; if(ev.en) en++; if(ev.eat) eaten++; if(ev.eat>me) me=ev.eat;
    if(MB(&m,0x4DD4)&&!g.d[0xD4]) { bad++; printf("fruit shown differently\n"); }  if(g.d[0xD4]&&MB(&m,0x4DD4)) { g.d[0xD4]=MB(&m,0x4DD4); g.d[0xD2]=MB(&m,0x4DD2); g.d[0xD3]=MB(&m,0x4DD3); } if(!MB(&m,0x4DD4)&&g.d[0xD4]){ g.d[0xD4]=0; g.d[0xD2]=g.d[0xD3]=0; } 
    int n=0; for(int a=0;a<256;a++) if(!ign[a]&&g.d[a]!=MB(&m,0x4D00+a)){ if(bad<12) printf(" 4D%02X model %02X game %02X (run %ld frame %ld)",a,g.d[a],MB(&m,0x4D00+a),run,fr); n++; } for(int a=0x0c;a<=0x12;a++) if(g.e[a]!=MB(&m,0x4E00+a)){ if(bad<12) printf(" 4E%02X %02X %02X",a,g.e[a],MB(&m,0x4E00+a)); n++; } for(int a=0x40;a<0x3c0;a++) if(g.t[a]!=m.mem[a]&&(g.t[a]==0x10||m.mem[a]==0x10||g.t[a]==0x14||m.mem[a]==0x14)){ n++; if(bad<12) printf(" tile %03X",a); }
    if(n){ if(bad<12) printf("\n"); bad++; on=0; } }
  printf("level %d: %ld frames, %ld stretches (longest %ld frames), %ld mismatches; deaths agreed %ld of %ld, fruits %ld, energizers %ld, ghosts eaten %ld (up to %d in a row)\n",L,fr,st,longest,bad,dead_ok,deaths,fruits,en,eaten,me);
  { G q; m=b; g_load(&q,&m); EV ev; clock_t t=clock(); long n=0; for(int i=0;i<20000;i++){ G w=q; for(int f=0;f<100;f++){ if(rnd()%9==0) d=1<<(rnd()&3); n++; if(gframe(&w,d,&ev)) break; } } printf("speed %.2f million frames/s\n",n/1e6/((double)(clock()-t)/CLOCKS_PER_SEC)); } }
