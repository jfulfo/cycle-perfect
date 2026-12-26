// chain2 DIR START.mov|- LASTLEVEL PROCS [SEED]: plays perfect levels one after the other from the end of an input file (- = power-on, DIP ED, coin and start).
// The file may end in the middle of a level: the rest of that level is played for everything that is left (a ghost that is still blue is eaten first if possible).
// Per level PROCS processes with different seeds; the first solution that the emulator confirms (all points left, no life lost) wins.
// Writes DIR/NNN.mov (from power-on to the first play frame of the level after NNN; 2 bytes per frame; levels up to 20, every tenth and the last) and DIR/log.txt. Resumes from the highest NNN.
#include "perf.h"
#include <unistd.h>
#include <signal.h>
#include <sys/wait.h>
#include <sys/stat.h>
#include <sys/mman.h>
#define MX 8000000
static u8 mv[MX][2]; static int mn; static M m; static void go(int a,int b){ mv[mn][0]=a; mv[mn++][1]=b; pm_step(&m,a,b); }
// the game's score has six digits and wraps at 1,000,000: tot is the full score, counted along the movie
static long tot; static int lsc; static void cnt(void){ int x=pm_score(&m,0); if(x!=lsc){ if(x<lsc&&lsc>900000&&x<100000&&tot>900000) tot+=x-lsc+1000000; else if(x<lsc||MB(&m,0x4E00)!=3) tot=x; else tot+=x-lsc; lsc=x; } }
static void load(const char*f){ FILE*o=fopen(f,"rb"); if(!o){ printf("no %s\n",f); exit(1);} mn=fread(mv,2,MX,o); fclose(o); pm_reset(&m,0xED); for(int i=0;i<mn;i++){ pm_step(&m,mv[i][0],mv[i][1]); cnt(); } }
static void save(const char*f){ char t[400]; sprintf(t,"%s.part",f); FILE*o=fopen(t,"wb"); fwrite(mv,2,mn,o); fclose(o); rename(t,f); }
typedef struct { volatile int lock,done; M m; int n,fr,p,tr,ds; u8 seg[200000][2]; } SH;
int main(int c,char**v){ setbuf(stdout,0); const char*dir=v[1]; int last=atoi(v[3]),NP=atoi(v[4]),SD=c>5?atoi(v[5]):1; mkdir(dir,0755); rom_load(); char fn[400]; int have=0; for(int i=255;i>0&&!have;i--){ sprintf(fn,"%s/%03d.mov",dir,i); if(!access(fn,R_OK)) have=i; }
  if(have) load((sprintf(fn,"%s/%03d.mov",dir,have),fn)); else if(v[2][0]!='-') load(v[2]); else { pm_reset(&m,0xED); for(int i=0;i<600;i++) go(0,0); for(int i=0;i<8;i++) go(COIN1,0); for(int i=0;i<30;i++) go(0,0); for(int i=0;i<8;i++) go(0,START1); }
  sprintf(fn,"%s/log.txt",dir); FILE*lg=fopen(fn,"a"); setbuf(lg,0); SH*sh=mmap(0,sizeof(SH),PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANONYMOUS,-1,0);
  fprintf(lg,"start: score %ld, movie %d frames\n",tot,mn);
  for(;;){ while(!(MB(&m,0x4E04)==3&&MB(&m,0x4E00)==3)) go(0,0); int L=MB(&m,0x4E13)+1; if(L>last) break; int lives=MB(&m,0x4E14),dots0=MB(&m,0x4E0E); if(!dots0) for(int i=0;i<5;i++) go(0,0); int s0=pm_score(&m,0);
    static G g; g_load(&g,&m); int bt=g.d[0xbd]|g.d[0xbe]<<8,bl=bt>1; int en=0; for(int h=0x21;h<=0x3a;h+=0x19){ if(T2(&g,0x24,h)==0x14) en++; if(T2(&g,0x38,h)==0x14) en++; } int fo=g.d[0xd2]&&g.d[0xd4]; S_nf=(dots0>=70)+(dots0>=170)-fo; S_msk=(1<<(4-en))-1; S_fcl=fo?100:0;
    static const int FV[13]={100,300,500,500,700,700,1000,1000,2000,2000,3000,3000,5000}; int want=(244-dots0-en)*10+en*50+(2-S_nf)*FV[L>13?12:L-1]+(bl?en*3000:0); if(dots0&&getenv("EXTRA")) want+=atoi(getenv("EXTRA")); int nb=0; if(dots0&&bl) for(int n=0;n<4;n++) nb+=g.d[0xa7+n]&&!g.d[0xac+n];
    pid_t pd[64]; time_t t0=time(0); sh->lock=sh->done=0; if(dots0) fprintf(lg,"level %d under way: %d dots eaten, %d energizers left, %d fruits to come, %d ghosts blue, lives %d, score %d\n",L,dots0,en,2-S_nf,nb,lives,s0);
    for(int p=0;p<NP;p++){ pd[p]=fork(); if(!pd[p]){ static u8 o[100000]; PW[0]=4; PW[1]=1; PW[2]=0.3; PW[3]=4; PW[4]=1; WB=20; M s=m; int n0=mn; for(int tr=0;;tr++){ int seed=SD*1000003+L*1009+p*97+tr*13; m=s; mn=n0; int bad=0,ex=0,pre=0; G h=g;
            if(nb&&(getenv("EXTRA")||(p+tr)%3)){ static R r[2]; P q; memset(&q,0,sizeof q); q.g=g; q.nf=S_nf; q.fr=0; BLUE=bt; maps(&g); NEEDG=1; int k=inner(&q,r,1,400+seed%50); NEEDG=4; if(k){ int s1=pm_score(&m,0); for(int i=0;i<r[0].nr;i++) for(int z=0;z<r[0].r[i].n;z++) go(JY[r[0].r[i].d],0),pre++; if(MB(&m,0x4DA5)) continue; if(tr<3) printf("  process %d: extra ghost after %d frames, +%d\n",p,pre,pm_score(&m,0)-s1); g_load(&h,&m); ex=1; } else if(tr<3) printf("  process %d: no extra ghost found\n",p); if(!k&&getenv("EXTRA")) continue; }
            int n=psearch(&h,(tr&1)?20:10,seed,1,o,0,4000); if(!n) continue; for(int i=0;i<n&&!bad;i++){ go(JY[o[i]],0); if(MB(&m,0x4DA5)) bad=1; } if(bad) { printf("level %d: emulator says dead\n",L); continue; } int w=0; while(!(MB(&m,0x4E04)==3&&MB(&m,0x4E13)==(L&255))&&w++<3000) go(0,0);
            int ds=pm_score(&m,0)-s0; if(ds<0) ds+=1000000; if(w>=3000||ds<want||MB(&m,0x4E14)<lives){ printf("level %d: replay gives %d of %d, lives %d -> %d, rejected\n",L,ds,want,lives,MB(&m,0x4E14)); continue; }
            if(__sync_lock_test_and_set(&sh->lock,1)) _exit(0); sh->m=m; sh->n=mn-n0; memcpy(sh->seg,mv+n0,2*(mn-n0)); sh->fr=n+pre; sh->p=p; sh->tr=tr; sh->ds=ds; __sync_synchronize(); sh->done=1; _exit(0); } } }
    int st; while(!sh->done) if(waitpid(-1,&st,0)<0) break; for(int p=0;p<NP;p++) kill(pd[p],SIGKILL); while(waitpid(-1,&st,0)>0); if(!sh->done){ fprintf(lg,"no result\n"); return 1; }
    m=sh->m; tot+=sh->ds; memcpy(mv+mn,sh->seg,2*sh->n); mn+=sh->n;
    fprintf(lg,"level %d: +%d%s, %d play frames, score %ld, lives %d, movie %d frames, %ld s (process %d, try %d)\n",L,sh->ds,sh->ds==want?"":" (more than the target)",sh->fr,tot,MB(&m,0x4E14),mn,(long)(time(0)-t0),sh->p,sh->tr+1); if(L<=20||L%10==0||L==last){ sprintf(fn,"%s/%03d.mov",dir,L); save(fn); } }
  return 0; }
