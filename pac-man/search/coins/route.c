// route SEED N LO HI [DSW]: legal games from power-on (coin, start, joystick only): the bot clears levels 1-4 without losing a life and reaches level 5 with a score in LO..HI.
// Writes .tmp/nat_SEED_i.mov (2 bytes a frame, up to the first frame of play on level 5).
#include "bot.h"
#include <time.h>
typedef struct { M m; int n; } SN; static SN sn[8]; static u8 in[120000][2];
int main(int c,char**v){ int seed=atoi(v[1]),N=atoi(v[2]),lo=atoi(v[3]),hi=atoi(v[4]),dsw=c>5?strtol(v[5],0,16):0xED; int goal=5; rom_load(); M m; pm_reset(&m,dsw); int n=0;
#define GO(a,b) (in[n][0]=(a),in[n++][1]=(b),pm_step(&m,a,b))
  brs=seed*7919+1; for(int i=0;i<600+seed%50;i++) GO(0,0); for(int i=0;i<8;i++) GO(COIN1,0); for(int i=0;i<30;i++) GO(0,0); for(int i=0;i<8;i++) GO(0,START1); while(MB(&m,0x4E04)!=3) GO(0,0); sn[1].m=m; sn[1].n=n; int made=0,k=1; int life0=MB(&m,0x4E14); long tries=0; int fail=0;
  while(made<N){ m=sn[k].m; n=sn[k].n; tries++; double mid=(lo+hi)/2.0; double want=mid*k/4; W w={1,brnd()%6,(brnd()%5)*0.5,15,60,200,150,40}; int ok=0; for(int i=0;i<3;i++) GO(0,0); G s; g_load(&s,&m); int d=J_L; EV ev; for(int f=0;f<9000;f++){ int sc=pm_score(&m,0); if(f%6==0){ W q=w; int left=244-MB(&m,0x4E0E); double proj=sc+10.0*left+40.0*0; q.ghost=proj<want-150?4+w.ghost*2:proj>want+100?-3:0.2; q.fruit=proj<want-250?40:proj>want?-5:5; if(proj<want-600) q.en=12; d=bot(&s,d,&q,0); } int r=gframe(&s,d,&ev); GO(d,0); if(r||MB(&m,0x4DA5)) break; if(s.e[0x0e]==0xf4){ ok=1; break; } }
    if(getenv("RV")) fprintf(stderr,"k%d ok%d score %d want %.0f dots %d\n",k,ok,pm_score(&m,0),want,MB(&m,0x4E0E)); int sc=pm_score(&m,0); if(ok&&k<4&&abs(sc-want)>1500) ok=0; if(ok&&k==4&&(sc<lo||sc>hi)) ok=0; if(!ok){ if(++fail>40&&k>1){ k--; fail=0; } continue; } fail=0; while(!(MB(&m,0x4E04)==3&&MB(&m,0x4E13)==k)) { GO(0,0); if(n>110000) return 1; }
    if(k<4){ k++; sn[k].m=m; sn[k].n=n; continue; } char nm[80]; sprintf(nm,".tmp/nat_%d_%d.mov",seed,made++); FILE*o=fopen(nm,"wb"); fwrite(in,2,n,o); fclose(o); printf("%s: level %d, score %d, lives %d, %d frames, %ld level attempts\n",nm,MB(&m,0x4E13)+1,pm_score(&m,0),MB(&m,0x4E14),n,tries); fflush(stdout); k=2+brnd()%3; } }
