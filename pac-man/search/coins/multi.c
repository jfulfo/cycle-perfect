// multi DIR START.mov PLAN LASTLEVEL PROCS [SEED]: a game with several gains of the known event. Plays from the end of START; PLAN is a text file, one line per level that is not plain:
//   LEVEL event EXTRA         the event is played on this level; EXTRA ghosts (0-3) are eaten after it
//   LEVEL give a,b,c,d SKIP   ghosts to eat at the four energizers (order may be shuffled), SKIP=1: leave the second fruit
// The clock at the start of an event level is varied by finishing the level before with many different lengths; each start is tried with all coin times. Success is judged by the score and lives only.
// Writes DIR/NNN.mov (to the first play frame after level NNN), DIR/NNNe.mov (to 5 frames after the gain on level NNN) and DIR/log.txt. Nothing is poked.
#include "perfm.h"
#include <unistd.h>
#include <signal.h>
#include <sys/wait.h>
#include <sys/stat.h>
#include <sys/mman.h>
#define MX 4000000
static u8 mv[MX][2]; static int mn; static M m; static void go(int a,int b){ mv[mn][0]=a; mv[mn++][1]=b; pm_step(&m,a,b); }
static void load(const char*f){ FILE*o=fopen(f,"rb"); if(!o){ printf("no %s\n",f); exit(1);} mn=fread(mv,2,MX,o); fclose(o); pm_reset(&m,0xED); for(int i=0;i<mn;i++) pm_step(&m,mv[i][0],mv[i][1]); }
static void save(const char*f){ char t[400]; sprintf(t,"%s.part",f); FILE*o=fopen(t,"wb"); fwrite(mv,2,mn,o); fclose(o); rename(t,f); }
typedef struct { volatile int lock,done; volatile long starts,solved; M m; int n,fr,p,tr,ds,T,k,k2; u8 seg[200000][2]; } SH; static SH*sh;
static int EVL[256],EXG[256],GV[256][4],SK[256];
// one frame with the time T at which the energizer's 50 points are about to be written (from the pacman project's src/race.c)
static int T,ate; static void frame(M*m){ int en=0; T=ate=0; while(m->cyc<FRAME_END){ if(m->irq_pend&&m->z.iff1&&!m->z.ei){ m->irq_pend=0; m->cyc+=z80_im2(m); } u16 pc=m->z.pc.w; if(pc==0x238D){ u16 p=MB(m,0x4C82)|MB(m,0x4C83)<<8; if(!m->irq_pend&&(MB(m,p)&0x80)){ int k=(FRAME_END-1-m->cyc)/37; if(k>0){ m->cyc+=k*37; m->z.hl.w=p; } } } else if(pc==0x23A7) en=(m->z.af.b.h==0x19&&m->z.bc.b.h==1); else if(pc==0x2A6E){ if(en){ T=m->cyc; en=0; } } else if(pc==0x1780) ate=1; m->cyc+=z80_step(m); } m->cyc-=FRAME_CYC; m->frame++; m->irq_pend=m->irq_mask; }
static u8 ev[4000][2]; static int ne;
// the event from the current state (first play frame of a level); on success its inputs are appended
static int event(int*TT,int*K,int*K2,int*best){ static M cp[70],q0; int pt=0,last=-1; q0=m; *best=0; for(int i=0;i<ne;i++){ for(int j=68;j>0;j--) if(i>1640) cp[j]=cp[j-1]; cp[0]=q0; pm_in(&q0,ev[i][0],ev[i][1]); frame(&q0); if(ate){ last=i-1; break; } pt=T; } if(last<1700||pt<48000) return 0;
  int sb=pm_score(&cp[1],0),lv=MB(&cp[1],0x4E14); *best=pt; if(pt<50676-1700) return 0; for(int k=1;k<60;k++) for(int k2=0;k2<=1&&k2<k;k2++){ M q=cp[k+1]; for(int j=k;j>=0;j--){ int co=(j>k-3?COIN1:0)|(k2&&j<=k2?COIN2:0); pm_in(&q,ev[last-j][0]|co,ev[last-j][1]); frame(&q); } if(T>*best) *best=T; if(T<50676||T>50686) continue; int t=T; for(int i=1;i<=4;i++) pm_step(&q,ev[last+i][0],ev[last+i][1]); int s=pm_score(&q,0)-sb; if(s<0) s+=1000000; if(s!=10050||MB(&q,0x4E14)!=lv) continue;
    for(int i=0;i<=last+4;i++){ int j=last-i,co=0; if(j>=0&&j<=k) co=(j>k-3?COIN1:0)|(k2&&j<=k2?COIN2:0); go(ev[i][0]|co,ev[i][1]); } *TT=t; *K=k; *K2=k2; return 1; } return 0; }
int main(int c,char**v){ setbuf(stdout,0); const char*dir=v[1]; int last=atoi(v[4]),NP=atoi(v[5]),SD=c>6?atoi(v[6]):1; mkdir(dir,0755); rom_load(); for(int i=0;i<256;i++) for(int j=0;j<4;j++) GV[i][j]=4;
  FILE*f=fopen(v[3],"r"); char ln[200]; while(fgets(ln,200,f)){ int L,a,b,cc,d,s; if(sscanf(ln,"%d event %d",&L,&a)==2) EVL[L]=1,EXG[L]=a; else if(sscanf(ln,"%d give %d,%d,%d,%d %d",&L,&a,&b,&cc,&d,&s)==6) GV[L][0]=a,GV[L][1]=b,GV[L][2]=cc,GV[L][3]=d,SK[L]=s; } fclose(f); f=fopen("notes/event113.mov","rb"); ne=fread(ev,2,4000,f); fclose(f);
  load(v[2]); char fn[400]; sprintf(fn,"%s/log.txt",dir); FILE*lg=fopen(fn,"a"); setbuf(lg,0); sh=mmap(0,sizeof(SH),PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANONYMOUS,-1,0); fprintf(lg,"start %s: level %d, score counter %d, movie %d frames\n",v[2],MB(&m,0x4E13)+1,pm_score(&m,0),mn);
  for(;;){ while(!(MB(&m,0x4E04)==3&&MB(&m,0x4E00)==3)) go(0,0); int L=MB(&m,0x4E13)+1; if(L>last) break; int lives=MB(&m,0x4E14),dots0=MB(&m,0x4E0E); if(EVL[L]&&!dots0){ fprintf(lg,"level %d is an event level and starts without the event\n",L); return 1; } if(!dots0) for(int i=0;i<5;i++) go(0,0); int s0=pm_score(&m,0);
    static G g; g_load(&g,&m); int bt=g.d[0xbd]|g.d[0xbe]<<8,bl=bt>1; int en=0; for(int h=0x21;h<=0x3a;h+=0x19){ if(T2(&g,0x24,h)==0x14) en++; if(T2(&g,0x38,h)==0x14) en++; } int fo=g.d[0xd2]&&g.d[0xd4]; S_nf=(dots0>=70)+(dots0>=170)-fo; S_msk=(1<<(4-en))-1; S_fcl=fo?100:0; S_skip=SK[L]; int nx=L<255&&EVL[L+1]; S_more=nx?500:0;
    static const int FV[13]={100,300,500,500,700,700,1000,1000,2000,2000,3000,3000,5000},GS[5]={0,200,600,1400,3000}; int fv=FV[L>13?12:L-1],want=(244-dots0-en)*10+en*50+(2-S_nf-S_skip)*fv; if(bl) for(int i=4-en;i<4;i++) want+=GS[GV[L][i]]; int xg=dots0?EXG[L]:0; for(int i=0,x=400;i<xg;i++,x*=2) want+=x;
    pid_t pd[64]; time_t t0=time(0); sh->lock=sh->done=0; sh->starts=sh->solved=0;
    for(int p=0;p<NP;p++){ pd[p]=fork(); if(!pd[p]){ static u8 o[100000]; PW[0]=4; PW[1]=1; PW[2]=0.3; PW[3]=4; PW[4]=1; WB=20; M s=m; int n0=mn; static int seen[200000]; int bestT=0; for(int tr=0;;tr++){ int seed=SD*1000003+L*1009+p*97+tr*13; m=s; mn=n0; G h=g; for(int i=0;i<4;i++) TGT[i]=GV[L][i]; if(!dots0){ int r=(p+tr)%4; for(int i=0;i<4;i++) TGT[i]=GV[L][(i+r)%4]; }
            if(xg){ static R r[2]; P q; memset(&q,0,sizeof q); q.g=g; q.nf=S_nf; BLUE=bt; maps(&g); NEEDG=xg; int k=inner(&q,r,1,1000+200*p+100*tr); if(!k){ printf("level %d: no %d extra ghosts\n",L,xg); continue; } for(int i=0;i<r[0].nr;i++) for(int z=0;z<r[0].r[i].n;z++) go(JY[r[0].r[i].d],0); if(MB(&m,0x4DA5)) continue; g_load(&h,&m); }
            static M s1; s1=m; int n1=mn; int n=psearch(&h,(tr&1)?20:10,seed,1,o,0,4000); if(!n){ printf("level %d: process %d try %d no solution, %ld s\n",L,p,tr+1,(long)(time(0)-t0)); continue; } __sync_fetch_and_add(&sh->solved,1); int ends=S_more?nend:1; if(S_more) printf("level %d: process %d try %d solved, %d endings, frames %d..%d, %ld s\n",L,p,tr+1,nend,ENDF[0],ENDF[nend-1],(long)(time(0)-t0));
            for(int e=0;e<ends;e++){ if(S_more) n=endpath(e,o); m=s1; mn=n1; int bad=0; for(int i=0;i<n&&!bad;i++){ go(JY[o[i]],0); if(MB(&m,0x4DA5)) bad=1; } if(bad) continue; int w=0; while(!(MB(&m,0x4E04)==3&&MB(&m,0x4E13)==L)&&w++<3000) go(0,0);
              int ds=pm_score(&m,0)-s0; if(ds<0) ds+=1000000; if(w>=3000||ds!=want||MB(&m,0x4E14)<lives){ if(e<2) printf("level %d: replay gives %d of %d, lives %d -> %d, rejected\n",L,ds,want,lives,MB(&m,0x4E14)); continue; }
              int TT=0,k=0,k2=0,best=0; if(nx){ if(seen[mn%200000]==mn) continue; seen[mn%200000]=mn; __sync_fetch_and_add(&sh->starts,1); int z=event(&TT,&k,&k2,&best); if(best>bestT) printf("level %d: process %d start %ld, largest T %d (needs 50676-50686)\n",L+1,p,sh->starts,bestT=best); if(!z) continue; }
              if(__sync_lock_test_and_set(&sh->lock,1)) _exit(0); sh->m=m; sh->n=mn-n0; memcpy(sh->seg,mv+n0,2*(mn-n0)); sh->fr=n; sh->p=p; sh->tr=tr; sh->ds=ds; sh->T=TT; sh->k=k; sh->k2=k2; __sync_synchronize(); sh->done=1; _exit(0); } } } }
    int st; while(!sh->done) if(waitpid(-1,&st,0)<0) break; for(int p=0;p<NP;p++) kill(pd[p],SIGKILL); while(waitpid(-1,&st,0)>0); if(!sh->done){ fprintf(lg,"no result\n"); return 1; }
    m=sh->m; memcpy(mv+mn,sh->seg,2*sh->n); mn+=sh->n; fprintf(lg,"level %d: +%d (as planned), %d play frames, score counter now %d, lives %d, movie %d frames, %ld s (process %d, try %d)\n",L,sh->ds,sh->fr,pm_score(&m,0),MB(&m,0x4E14),mn,(long)(time(0)-t0),sh->p,sh->tr+1);
    if(nx) fprintf(lg,"level %d EVENT: T %d, coins %d,%d, found after %ld different starts from %ld solutions of level %d; score counter %d, lives %d\n",L+1,sh->T,sh->k,sh->k2,sh->starts,sh->solved,L,pm_score(&m,0),MB(&m,0x4E14)); sprintf(fn,nx?"%s/%03de.mov":"%s/%03d.mov",dir,nx?L+1:L); save(fn); }
  return 0; }
