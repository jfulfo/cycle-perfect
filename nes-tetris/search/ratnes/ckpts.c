/* Plays our Tetris movie on the ratnes project's clocked.c. usage: ckpts ROM movie DOT GET SHIFT REV N [A B]
 * prints the RAM in hex, pc and s at the pictures listed in the file "pts" (multiples of 1000, one per line), as tools/moment.cpp wants them; with A B: compares the whole machine after pictures A and B. */
#include "clocked.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static CkRom rom; static CkState s,a,b;
static uint8_t rev(uint8_t v){ uint8_t r=0; for(int i=0;i<8;i++) r|=(v>>i&1)<<(7-i); return r; }
int main(int c,char**v){ char err[200]; if(c<8||ck_load(v[1],&rom,err,sizeof err)){ fprintf(stderr,"load: %s\n",err); return 2; }
  FILE*f=fopen(v[2],"rb"); if(!f) return 2; CkPhase ph={(uint8_t)atoi(v[3]),(uint8_t)atoi(v[4])}; int sh=atoi(v[5]),rv=atoi(v[6]); long N=atol(v[7]),A=c>9?atol(v[8]):-1,B=c>9?atol(v[9]):-1; CkRun r={0}; for(int i=0;i<sh;i++) fgetc(f);
  clock_t t=clock(); long maxlev=0,wraps=0; int last=0;
  for(long p=1;p<=N;p++){ int k=fgetc(f); if(k==EOF){ fprintf(stderr,"movie ended at %ld\n",p); break; } uint8_t m=rv?rev((uint8_t)k):(uint8_t)k;
    CkError e=p==1?ck_init(&rom,&r,&s,ph,0):ck_frame(&rom,&r,&s,m,0);
    if(e){ fprintf(stderr,"picture %ld: %s at %04X (%04X); level %d\n",p,ck_error(e),r.err_pc,r.err_addr,s.ram[0x44]); return 3; }
    int L=s.ram[0x44]; if(L>maxlev) maxlev=L; if(last==255&&L==0) wraps++; last=L;
    if(p%1000==0){ uint8_t q[CK_RAM]; ck_sample(&r,&s,q); uint32_t h=2166136261u; for(int i=0;i<0x755;i++) h=(h^q[i])*16777619u; { static FILE*L; static long nx=-1; if(!L){ L=fopen("pts","r"); if(fscanf(L,"%ld",&nx)!=1) nx=-1; } if(p==nx){ printf("%ld ",p); for(int i=0;i<0x755;i++) printf("%02X",q[i]); printf(" pc %04X s %02X\n",s.pc,s.s); fflush(stdout); if(fscanf(L,"%ld",&nx)!=1) return 0; } } }
    if(p==A) a=s; if(p==B) b=s; }
  fprintf(stderr,"dot %s get %s shift %d rev %d: %ld pictures, mode %02X state %02X level %d (highest %d, wraps %ld), pieces-state %02X, instructions %llu, %.1f s\n",v[3],v[4],sh,rv,N,s.ram[0xC0],s.ram[0x68],s.ram[0x44],maxlev,wraps,s.ram[0x48],(unsigned long long)r.instrs,(double)(clock()-t)/CLOCKS_PER_SEC);
  if(B>0&&B<=N){ ck_rebase(&a); ck_rebase(&b); long d=0; const uint8_t*x=(const uint8_t*)&a,*y=(const uint8_t*)&b; for(size_t i=0;i<sizeof a;i++) if(x[i]!=y[i]){ if(d++<40) fprintf(stderr," %s%zu=%02X/%02X",i<2048?"ram ":"state ",i,x[i],y[i]); } fprintf(stderr,"\nafter %ld and %ld: %ld of %zu bytes differ\n",A,B,d,sizeof a); }
  return 0; }
