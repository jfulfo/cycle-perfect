// arrive7 THREADS BEAM OUTDIR MOVIE...  (movies without .in, each ending on the first play frame of 22-6): look for seven rivets from each arrival
#ifndef FIXED // -DFIXED: fixed-wait model, no sound processor
#define WITH_SND
#endif
#include <omp.h>
#include "dk.h"
#include "movie.h"
#include "route7s.h"
static int PP[128][16][3],NP[128];
static int load(const char*nm,int k,M*m,Mv*v){ char fn[300]; sprintf(fn,"%s.in",nm); FILE*f=fopen(fn,"rb"); if(!f) return 0; sprintf(fn,"%s.poke",nm); FILE*p=fopen(fn,"r"); while(p&&fscanf(p,"%d %d %d",&PP[k][NP[k]][0],&PP[k][NP[k]][1],&PP[k][NP[k]][2])==3) NP[k]++; if(p) fclose(p); dk_reset(m,0x80); u8 b[2]; while(fread(b,1,2,f)==2){ for(int i=0;i<NP[k];i++) if(PP[k][i][0]==v->n) m->ram[PP[k][i][1]-0x6000]=PP[k][i][2]; mv_fr(m,v,b[0],b[1]); } fclose(f); return 1; }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); int nt=atoi(v[1]),bw=atoi(v[2]); static M b0; Mv t0={0}; mv_start(&b0,&t0,600,22,5); read_ladders(&b0); r7_init(b0.vid); npk=0; int ok=0,h[9]={0},tot=0;
  #pragma omp parallel for num_threads(nt) schedule(dynamic,1)
  for(int i=4;i<c;i++){ M*m=malloc(sizeof(M)); Mv mv={0}; if(!load(v[i],i-4,m,&mv)){ printf("no %s\n",v[i]); continue; } if(G(m,0x6229)!=22||G(m,0x6227)!=4||G(m,0x600A)!=0x0C){ printf("%s does not end on 22-6\n",v[i]); continue; }
    u8 out[1300]; int best,st=mv.n; int r=r7_run(m,bw,1106,i*31,out,&best); 
    #pragma omp critical
    { tot++; h[best]++; printf("%s: start frame %d, random bytes %02x %02x %02x, lives %d, score %02X%02X%02X: %s %d, best %d\n",v[i],st,G(m,0x6018),G(m,0x6019),G(m,0x601A),G(m,0x6228),G(m,0x60B4),G(m,0x60B3),G(m,0x60B2),r?"SEVEN at play frame":"no",r,best);
      if(r){ ok++; for(int k=0;k<r;k++) mv_fr(m,&mv,out[k],0); for(int e=0;e<900;e++) mv_fr(m,&mv,0,0); const char*s=strrchr(v[i],'/'); char fn[300]; sprintf(fn,"%s/seven_%s",v[3],s?s+1:v[i]); npk=NP[i-4]; for(int q=0;q<npk;q++) for(int z=0;z<3;z++) pk[q][z]=PP[i-4][q][z]; mv_save(&mv,fn); npk=0; } }
    free(m); free(mv.b); }
  printf("arrivals %d, seven rivets from %d; best rivets:",tot,ok); for(int i=0;i<9;i++) printf(" %d:%d",i,h[i]); puts(""); }
