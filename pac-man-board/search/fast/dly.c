// dly NDELAY STEP MOVIE...: each recording with 0, STEP, 2*STEP ... empty frames before it: does the play stay the same, T of the energizer events with a ghost eaten in the same frame, and every wrong addition.
// Right sum: the points of every call of the game's own score routine (2A5A, index in B, table at 2B17) added up here without the bug. A wrong addition is a change of (score - right sum).
#include "pm.h"
#include <unistd.h>
#define MX 4000000
static u8 b[MX][2]; static int T,ate,en; static long expd; static int calls;
static void frame(M*m){ T=ate=en=0; calls=0; while(m->cyc<FRAME_END){ if(m->irq_pend&&m->z.iff1&&!m->z.ei){ m->irq_pend=0; m->cyc+=z80_im2(m); } u16 pc=m->z.pc.w; if(pc==0x238D){ u16 p=MB(m,0x4C82)|MB(m,0x4C83)<<8; if(!m->irq_pend&&p>=0x4CC0&&p<0x4D00&&(MB(m,p)&0x80)) idle(m,FRAME_END-1,p); }
   else if(pc==0x23A7) en=(m->z.af.b.h==0x19&&m->z.bc.b.h==1); else if(pc==0x2A6E){ if(en){ T=m->cyc; en=0; } } else if(pc==0x2A5A){ if(MB(m,0x4E00)!=1){ int i=m->z.bc.b.h; expd+=bcd(ROM[0x2B17+2*i])+100*bcd(ROM[0x2B18+2*i]); calls++; } } else if(pc==0x1780) ate=1; m->cyc+=z80_step(m); }
  m->cyc-=FRAME_CYC; m->frame++; if(m->irq_mask){ if(m->irq_pend) m->lag++; m->irq_pend=1; } }
int main(int c,char**v){ rom_load(); int ND=atoi(v[1]),ST=atoi(v[2]); int L=getenv("L")?atoi(getenv("L")):3; int verb=getenv("V")!=0,tail=getenv("TAIL")?atoi(getenv("TAIL")):8; for(int a=3;a<c;a++){ FILE*f=strstr(v[a],".gz")?popen(({static char q[700]; sprintf(q,"gzip -dc '%s'",v[a]); q;}),"r"):fopen(v[a],"rb"); if(!f) continue; int n=fread(b,2,MX,f); fclose(f); if(n<900) continue;
   static M w,m; pm_reset(&w,0xCD); w.cyc=L-3; int tot=0,wr=0; char*z=strrchr(v[a],'/'); z=z?z+1:v[a]; int tl=99999999,th=0,ref=0;
   for(int d=0;d<ND;d++){ for(int i=0;d&&i<ST;i++) pm_step(&w,0,0); m=w; int pT=0,wrong=0,mT=0,df0=0,base=0,on=0,fin=0,lagg=0; long l0=0; for(int i=0;i<n+tail;i++){ int x=i<n?b[i][0]:b[n-1][0]&15,y=i<n?b[i][1]:0; pm_in(&m,x,y); long e0=expd; frame(&m); int s=pm_score(&m,0),g=MB(&m,0x4E00)==3; if(g&&!on&&i>600){ on=1; expd=0; l0=m.lag; } if(!on) continue; if(!g){ break; }
        int df=s-(int)(expd%1000000); if(!calls&&!T&&df!=df0){ wrong++; if(verb) printf("  %s delay %d frame %d level %d: score %d right %ld (T %d before)\n",z,d*ST,i,MB(&m,0x4E13)+1,s,expd,pT); df0=df; } if(ate&&pT>30000){ mT=pT; if(pT<tl) tl=pT; if(pT>th) th=pT; } if(T) pT=T; else if(!ate) pT=0; fin=s; lagg=m.lag-l0; }
      if(d==0) ref=expd; tot++; if(wrong) wr++; if(verb) printf("  delay %d: T of the last event %d, right sum at the end %ld, lag %d\n",d*ST,mT,expd,lagg); }
   printf("%s: %d delays, wrong additions at %d, T %d-%d\n",z,tot,wr,tl,th); fflush(stdout); } }
