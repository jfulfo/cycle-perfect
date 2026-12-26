// runmv MOVIE [DELAY]: play a recording (DELAY empty frames first), score and level where they end; wrong additions; env L = clock of the first fetch, UNM, PMWAIT
static long up[65536]; static int upa[65536];
#define UNMHOOK(m,a) do{ int p=((M*)(m))->z.pc.w; up[p]++; upa[p]=(a); }while(0)
#include "pm.h"
static u8 mv[8000000]; static M m;
int main(int c,char**v){ rom_load(); char cmd[600]; int gz=strstr(v[1],".gz")!=0; FILE*f; if(gz){ snprintf(cmd,600,"gzip -dc %s",v[1]); f=popen(cmd,"r"); } else f=fopen(v[1],"rb"); int n=fread(mv,1,sizeof mv,f)/2; int D=c>2?atoi(v[2]):0; pm_reset(&m,0xCD); int L=getenv("L")?atoi(getenv("L")):3; m.cyc=L-3;
  for(int i=0;i<D;i++) pm_step(&m,0,0); int ps=0,pl=-1,lv=0; int st=0; for(int i=0;i<n;i++){ pm_step(&m,mv[2*i],mv[2*i+1]); int s=pm_score(&m,0),l=MB(&m,0x4E13)+1,g=MB(&m,0x4E00); if(g==3&&!st) st=i; if(l!=lv&&g==3){ if(getenv("V")) printf(" level %d at frame %d, score %d\n",l,i,s); lv=l; } int d=s-ps; if(d&&g==3&&(d<0||(d>1650&&d!=2000&&d!=3000&&d!=5000))) printf(" frame %d level %d: %d -> %d\n",i,l,ps,s); if(g==3) { pl=s; } ps=s; }
  printf("%s delay %d L %d: play from frame %d, last score in play %d, level %d, lives left %d, mode %d; unmapped reads %u (of value 1B %ld):",v[1],D,L,st,pl,lv,MB(&m,0x4E14),MB(&m,0x4E00),pm_badrd,U_1b); for(int p=0;p<65536;p++) if(up[p]) printf(" pc %04X %ld (%04X)",p,up[p],upa[p]); puts(""); }
