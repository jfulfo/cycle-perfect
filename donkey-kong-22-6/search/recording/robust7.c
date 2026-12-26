// Seven rivets on a set-up 22-6 from many starting values. Nothing but level and screen list is poked; the random bytes, frame counter
// and idle count come from when the coin goes in. robust7 FIRSTCOIN COUNT BEAM SAVEDIR-or-- [LIM] : one line per start
#ifndef FIXED // -DFIXED: fixed-wait model, no sound processor
#define WITH_SND
#endif
#include <omp.h>
#include "dk.h"
#include "movie.h"
#include "route7s.h"
int main(int c,char**v){ setbuf(stdout,0); rom_load(); int c0=atoi(v[1]),n=atoi(v[2]),bw=atoi(v[3]); static M b0; Mv t0={0}; mv_start(&b0,&t0,600,22,5); read_ladders(&b0); r7_init(b0.vid); int LIM=c>5?atoi(v[5]):1106; int ok=0; int h[9]={0};
  #pragma omp parallel for num_threads(getenv("NT")?atoi(getenv("NT")):8) schedule(dynamic,1)
  for(int i=0;i<n;i++){ M*m=malloc(sizeof(M)); Mv mv={0}; 
    #pragma omp critical
    { npk=0; mv_start(m,&mv,c0+i,22,5); }
    u8 out[1300]; int best,start=mv.n; int seedr=G(m,0x6018)|G(m,0x6019)<<8|G(m,0x601A)<<16; int r=r7_run(m,bw,LIM,i,out,&best);
    #pragma omp critical
    { h[best]++; if(r) ok++; printf("coin %d: play starts after %d frames, 6018/6019/601A = %02x %02x %02x: %s at play frame %d, best %d\n",c0+i,start,seedr&255,seedr>>8&255,seedr>>16,r?"SEVEN":"no",r,best);
      if(r&&v[4][0]!='-'){ for(int k=0;k<r;k++) mv_add(&mv,out[k],0); M q=*m; for(int k=0;k<r;k++) mv_fr(&q,0,out[k],0); int e=0; while(e<400&&G(&q,0x600A)==0x0C){ mv_fr(&q,&mv,0,0); e++; } for(e=0;e<300;e++) mv_add(&mv,0,0); npk=4; int P[4][2]={{0x6229,22},{0x622A,0x78},{0x622B,0x3A},{0x6227,4}}; int pf=pk[0][0]-0; (void)pf; char fn[300]; sprintf(fn,"%s/seven_%d",v[4],c0+i); Mv z={0}; static M zz; int save=npk; npk=0; mv_start(&zz,&z,c0+i,22,5); mv_save(&mv,fn); free(z.b); } }
    free(m); free(mv.b); }
  printf("starts %d, seven rivets from %d; best rivets histogram:",n,ok); for(int i=0;i<9;i++) printf(" %d:%d",i,h[i]); puts(""); }
