// fire timing: one frame press at lead cycles before a game frame start -> does the shot appear in that game frame?
#include "core.h"
#include "load.h"
#define IRQ 6144
static int idle(S*s){ return (s->pc>=0xc7a7&&s->pc<=0xc7ac)||s->ram[0x53]>=3; }
static u64 nextg(S*s){ int k=8-s->ram[0x53]; if(k<0)k=0; return s->e_irq+(u64)k*IRQ; }
static void step(S*s,int b,int k){ run(s); s->pend_b=b; s->knob=k; }
static int nshot(S*s,int y){ int n=0; for(int i=0;i<8;i++) if(s->ram[0x2d3+i]==y) n++; return n; }
int main(int ac,char**av){ load_all(getenv("ROMDIR")?getenv("ROMDIR"):"local"); int n; u8*m=load_movie(av[1],&n); static S s; power_on(&s);
 for(int i=0;i<n;i++) step(&s,m[2*i],m[2*i+1]);
 printf("f%d score %02X%02X%02X nym %d spd %02X%02X idle %d\n",s.frame,s.ram[0x42],s.ram[0x41],s.ram[0x40],s.ram[0x3ab],s.ram[0x168],s.ram[0x163],idle(&s));
 int k=m[2*n-1]; for(int i=0;i<30;i++) step(&s,0,k);
 int hist[60][4]={0};
 for(int t=0;t<400;t++){ step(&s,0,k); if(!idle(&s)||s.dead) continue; if(s.ram[0]!=4||s.ram[0x201]>=0x80) break; S a=s; u64 X=nextg(&a); u64 now=a.e_frm-25200; int lead=(int)(X-now)/1000; a.pend_b=4; 
  for(int j=0;j<12;j++){ step(&a,0,k); // look at y=19 right after each game frame
    if(idle(&a)&&nshot(&a,0x19)){ u64 st=nextg(&a)-9*IRQ; int d=(int)(((s64)(st-X))/ (9*IRQ) + ((s64)(st-X)<0?-1:0)); if(d>=0&&d<3) hist[lead][d]++; else hist[lead][3]++; break; } } }
 for(int i=0;i<60;i++) if(hist[i][0]+hist[i][1]+hist[i][2]+hist[i][3]) printf("lead %dk: %d %d %d other %d\n",i,hist[i][0],hist[i][1],hist[i][2],hist[i][3]); }
