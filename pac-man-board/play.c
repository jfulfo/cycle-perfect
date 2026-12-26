// Plays a recording in our model of the Pac-Man board (pm.h) and tells what happened to the score.
//   play ROMDIR INPUTS [option=value ...]        INPUTS: two bytes for each picture from reset on, not packed; see pm.h
//   tunnel=never   the byte that a ghost in the tunnel makes the program read is never 1B (default)      tunnel=always  it is always 1B
//   tunnel=last    it is what the picture read last       tunnel=noise   the same, with random zeros turned into ones
//   tunnel=33      it is 1B by chance, once in 33 reads   tunnel=half    1B every second time, by chance     one=N   1B only at read N (0, 1, 2, ...)
//   seed=1         for the three with chance              first=3        clock after the vertical blank at which the first instruction begins
//   coin=N         the coin in picture N, and the start button moved with it; the joystick stays where it is
//   ready=1        the joystick of each level begins when play begins there, whenever that is, as a replayer could do it that waits for READY! to go;
//                  ready=2 for recording B, whose levels are timed with tunnel=always
//   waits=0        no waits, as in MAME                   switches=C9    the board's switches; C9 = as set at the factory, 3 lives; CD = 5 lives
//   until=N        stop after N pictures
// Every picture is computed; there are no shortcuts. A whole game takes about a minute.
#include "pm.h"
static u64 rs; static u64 xr(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int rule; static long reads,ones,one=-1;
static int tunnel(void*m){ int v; switch(rule){ case 1: v=0x1B; break; case 2: v=lastvideo(m); break; case 3: v=lastvideo(m)|(int)(xr()>>20&xr()>>30&255); break;
  case 4: v=(xr()>>20)%33?0xBF:0x1B; break; case 5: v=xr()>>30&1?0x1B:0xBF; break; default: v=0xBF; } if(reads++==one) v=0x1B; ones+=v==0x1B; return v; }
static u8 mv[8000000]; static M m; static int n;
static int begins[600],ends[600],np;
static int inplay(void){ return MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3; }
static void group(long s){ if(s>=1000000) printf("%ld,%03ld,%03ld",s/1000000,s/1000%1000,s%1000); else if(s>=1000) printf("%ld,%03ld",s/1000,s%1000); else printf("%ld",s); }
int main(int c,char**v){
  if(c<3){ fprintf(stderr,"play ROMDIR INPUTS [option=value ...]\n"); return 2; }
  const char*names[]={"never","always","last","noise","33","half"}; int first=3,coin=-1,ready=0,sw=0xC9,until=0; long seed=1;
  for(int i=3;i<c;i++){ char*e=strchr(v[i],'='); int ok=0; if(e){ int k=e-v[i]; e++; ok=1;
      if(!strncmp(v[i],"tunnel",k)){ ok=0; for(int r=0;r<6;r++) if(!strcmp(e,names[r])) rule=r,ok=1; }
      else if(!strncmp(v[i],"seed",k)) seed=atol(e); else if(!strncmp(v[i],"first",k)) first=atoi(e); else if(!strncmp(v[i],"coin",k)) coin=atoi(e); else if(!strncmp(v[i],"ready",k)) ready=atoi(e);
      else if(!strncmp(v[i],"one",k)) one=atol(e); else if(!strncmp(v[i],"until",k)) until=atoi(e); else if(!strncmp(v[i],"waits",k)) waits=atoi(e); else if(!strncmp(v[i],"switches",k)) sw=strtol(e,0,16); else ok=0; }
    if(!ok){ fprintf(stderr,"what is %s?\n",v[i]); return 2; } }
  rom_load(v[1]); FILE*f=fopen(v[2],"rb"); if(!f){ fprintf(stderr,"cannot read %s\n",v[2]); return 2; } n=fread(mv,1,sizeof mv,f)/2; fclose(f);
  int cf=0,coins=0,starts=0,other=0; while(cf<n&&!(mv[2*cf]&COIN1)) cf++;
  for(int i=0;i<n;i++){ int a=mv[2*i],b=mv[2*i+1],pa=i?mv[2*i-2]:0,pb=i?mv[2*i-1]:0; coins+=(a&COIN1)&&!(pa&COIN1); starts+=(b&START1)&&!(pb&START1); other+=(a&~(15|COIN1))||(b&~START1); }
  if(coin<0) coin=cf; int sh=coin-cf;
  if(ready){ int r=rule; long o=one; rule=ready==2; one=-1; pm_reset(&m,sw); int w=0; for(int i=0;i<n&&(!until||i<until+200);i++){ pm_step(&m,mv[2*i],mv[2*i+1]); int p=inplay()&&i>cf; if(p&&!w) begins[np++]=i+1; if(!p&&w) ends[np-1]=i+1; w=p; } if(np&&!ends[np-1]) ends[np-1]=n; rule=r; one=o; reads=ones=0; }
  rs=88172645463325252ULL+(u64)seed*0x9E3779B97F4A7C15ULL; for(int i=0;i<20;i++) xr();
  printf("inputs: %d pictures, %d coin (picture %d), %d press of the start button, %s\n",n,coins,coin,starts,other?"AND OTHER SWITCHES":"otherwise only the joystick");
  int sf=0; while(sf<n&&!(mv[2*sf+1]&START1)) sf++;                              // the score counts from the start button on
  pm_reset(&m,sw); m.cyc=first-3; long score=0,million=0,from=0; int level=0,wrong=0,k=0,j=0,w=0,open=0,N=ready?n+60000:n; if(until&&until<N) N=until;
  for(int i=0;i<N;i++){ int x=0,y=0,q=i-sh;
    if(!ready){ if(q>=0&&q<n) x=mv[2*q]&~15,y=mv[2*q+1]; if(i<n) x|=mv[2*i]&15; }
    else { if(q>=0&&np&&q<begins[0]) x=mv[2*q],y=mv[2*q+1]; if(w&&k>0&&k<=np&&begins[k-1]+j<ends[k-1]) x|=mv[2*(begins[k-1]+j)]&15,j++; }
    pm_step(&m,x,y); if(ready){ int p=inplay()&&i>coin; if(p&&!w) k++,j=0; w=p; }
    if(i<=sf+sh) continue; if(MB(&m,0x4E00)!=3){ if(ready&&i>coin+2000) break; continue; }
    level=MB(&m,0x4E13)+1; int s=pm_score(&m); if(!score&&s>2000) continue; if(s==score) continue;
    if(score>900000&&s<100000) million++,score-=1000000;                          // the game counts only six digits
    long d=s-score; int bad=d<0||(d>1650&&d!=2000&&d!=3000&&d!=5000);
    if(d<0&&d>-100&&!open) open=1,from=score;                                     // a picture that ends in the middle of an addition; the next one tells
    else if(bad||open){ if(!open) from=score; long e=s-from; if(open&&e>=0&&e<=1650) ; else { wrong++; printf("picture %d, level %d: WRONG ADDITION, from ",i,level); group(million*1000000+from); printf(" to "); group(million*1000000+s); puts(""); } open=0; }
    score=s; }
  printf("end: "); group(million*1000000+score); printf(" points, level %d; wrong additions %d; tunnel reads %ld, of them 1B %ld\n",level,wrong,reads,ones);
  return 0; }
