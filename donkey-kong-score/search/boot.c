// boot THREADS COINMAX GAPMAX : from which reset moments (class by class) and coin / start times do all settings of the bundle play the same game until the player has control?
// Prints how long bundles stay equal. Build with -DFIXED -DREALW -DNSET=4 -fms-extensions
#include <omp.h>
#include "dk.h"
#include "movie.h"
static u64 hs(M*m){ u64 h=14695981039346656037ull; for(int s=0;s<NSET;s++){ M1*a=s?&m->alt[s-1]:(M1*)m; for(int i=0;i<0xC00;i++) h=(h^a->ram[i])*1099511628211ull; h=(h^a->cyc)*1099511628211ull; h=(h^a->z.pc.w)*1099511628211ull; } return h; }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); e_ph=0; int NT=atoi(v[1]),CM=atoi(v[2]),GM=atoi(v[3]); static u64 H[50688]; static u8 dead[50688];;
  #pragma omp parallel for num_threads(NT) schedule(dynamic,64)
  for(int p=0;p<50688;p++){ M m; dk_reset(&m,0x80); m.cyc=p; for(int s=0;s<NSET-1;s++) m.alt[s].cyc=p; for(int i=0;i<30;i++) mv_fr(&m,0,0,0); H[p]=hs(&m); dead[p]=m.div; }
  static int rep[50688],cnt[50688]; int nc=0,nd=0; for(int p=0;p<50688;p++){ if(dead[p]){ nd++; continue; } int k=0; while(k<nc&&H[rep[k]]!=H[p]) k++; if(k==nc){ rep[nc++]=p; cnt[k]=0; } cnt[k]++; } int mx=0; for(int k=0;k<nc;k++) if(cnt[k]>mx) mx=cnt[k];
  printf("reset moments: %d of 50688 differ between the settings within 30 frames; the others give %d classes, the largest with %d moments\n",nd,nc,mx);
  static long len[16]; long tot=0,good=0;
  #pragma omp parallel for num_threads(NT) schedule(dynamic,1)
  for(int k=0;k<nc;k++){ M a; dk_reset(&a,0x80); a.cyc=rep[k]; for(int s=0;s<NSET-1;s++) a.alt[s].cyc=rep[k]; int n=0; while(n<30) mv_fr(&a,0,0,0),n++;
    for(int co=30;co<CM&&!a.div;co++){ M b=a; for(int i=0;i<6;i++) mv_fr(&b,0,0,0x80); for(int g=0;g<GM&&!b.div;g++){ if(g>=8){ M d=b; for(int i=0;i<6;i++) mv_fr(&d,0,0,4); int t=0; while(!d.div&&t<2000&&!(G(&d,0x6005)==3&&G(&d,0x600A)==0x0C)) mv_fr(&d,0,0,0),t++;
            #pragma omp atomic
            tot++;
            int q=t/64>15?15:t/64;
            #pragma omp atomic
            len[q]++;
            if(!d.div&&t<2000){
              #pragma omp critical
              { good++; if(good<=2000) printf("OK phase %d share %d coin %d gap %d control after %d random %02x %02x\n",rep[k],cnt[k],co,g,co+6+g+6+t,G(&d,0x6018),G(&d,0x6019)); } } }
        mv_fr(&b,0,0,0); } mv_fr(&a,0,0,0); } }
  printf("%ld tries, %ld reach control; ended after 64 x frames:",tot,good); for(int i=0;i<16;i++) printf(" %ld",len[i]); puts(""); return 0; }
