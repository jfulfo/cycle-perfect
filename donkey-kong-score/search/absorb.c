// absorb MOVIE A B THREADS N SEED ["frame value" ...] : what one changed stick byte does. For every change the lap A..B is played next to the unchanged one; the complete state (but R, WZ, Q, frame number) is compared in every frame.
// N random changes, and the changes named. Prints for how many frames the two differ and whether they are equal at B.
#include <stddef.h>
#include <omp.h>
#include "dk.h"
#include "movie.h"
static void cl(M*x){ x->frame=0; x->lag=0; x->z.r=0; x->z.wz.w=0; x->z.q=0; }
static int eq(const M*a,const M*b){ M x=*a,y=*b; cl(&x); cl(&y); x.in0=y.in0; x.in2=y.in2; return !memcmp(&x,&y,offsetof(M,lag)); }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); static M s; Mv mv={0}; dk_reset(&s,0x80); long A=atol(v[2]),B=atol(v[3]); int NT=atoi(v[4]),N=atoi(v[5]); srand(atoi(v[6])); FILE*f=fopen(v[1],"rb"); u8 b[2]; M*ck=malloc(sizeof(M)*((B-A)/4096+2)); long n=0; while(n<B&&fread(b,1,2,f)==2){ if(n>=A&&(n-A)%4096==0) ck[(n-A)/4096]=s; mv_fr(&s,&mv,b[0],b[1]); n++; } printf("unchanged lap closes: %s\n",eq(&s,&ck[0])?"yes":"NO");
  int T=N+c-7; long*fr=malloc(T*8); int*va=malloc(T*4); static const int IN[6]={0,1,2,4,8,16}; for(int i=0;i<T;i++) if(i<c-7) sscanf(v[7+i],"%ld %d",&fr[i],&va[i]); else do{ fr[i]=A+1+(rand()*32768L+rand())%(B-A); va[i]=IN[rand()%6]; } while(mv.b[2*(fr[i]-1)]==va[i]);
  int closed=0,none=0,same=0,open=0; 
  #pragma omp parallel for num_threads(NT) schedule(dynamic,1)
  for(int i=0;i<T;i++){ long k=(fr[i]-1-A)/4096,t=A+k*4096; M x=ck[k],y=x; long df=0,last=0; int alive=1; for(;t<B;t++){ int o=mv.b[2*t],in=t+1==fr[i]?va[i]:o; x.in0=o; x.in2=0; dk_frame(&x); y.in0=in; y.in2=0; dk_frame(&y); int e=eq(&x,&y); if(!e){ df++; last=t+1; } if(e&&t+1>fr[i]+1) break; if(df>20000){ last=-1; break; } }
    #pragma omp critical
    { if(last<0){ open++; } else if(last==B) open++; else closed++; if(!df) none++; if(i<c-7||i<c-7+12) printf("frame %ld: %02x -> %02x: differs in %ld frames, %s\n",fr[i],mv.b[2*(fr[i]-1)],va[i],df,last<0?"more than 20,000 frames without coming back":last==B?"still different at the end":"then equal again"); } }
  printf("%d changes: %d come back to the same state (%d of them never differ), %d do not\n",T,closed,none,open); return 0; }
