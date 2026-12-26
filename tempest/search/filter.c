// filter MOVIES...: how often do the nine spikes and the player last 150 game frames after the lost life? Analysis only: the score bug's flag is off in the test copies.
#include "core.h"
#include "load.h"
int main(int ac,char**av){ load_all(getenv("ROMDIR")?getenv("ROMDIR"):"local"); u64 r=88172645463325252ull; int N=atoi(av[1]);
 for(int a=2;a<ac;a++){ int n; u8*m=load_movie(av[a],&n); static S s0,s; power_on(&s0); for(int i=0;i<n;i++){ s0.in_b=m[2*i]; s0.in_k=m[2*i+1]; run(&s0); } s0.ram[0x455]=0; s0.ram[0x11b]=0; int ok=0,cut=0,die=0; long tot=0;
  for(int t=0;t<N;t++){ s=s0; int k=s.knob,b=0,tg=(int)(r%7)*16+8,i; for(i=0;i<330;i++){ r^=r<<13; r^=r>>7; r^=r<<17; if(r%23==0) tg=(int)(r/23%7)*16+8; int pos=(s.ram[0x51]-s.ram[0x50])&255, d=((tg-pos+128)&255)-128; int st=d>7?7:d<-7?-7:d; k=(k-st)&15; int me=s.ram[0x200]&15; b=(me<7&&abs(d)<8&&(r>>40)%3==0)?4:0; s.in_b=b; s.in_k=k; run(&s);
    int c=0; for(int l=7;l<16;l++) if(s.ram[0x3ac+l]!=s0.ram[0x3ac+l]) c=1; if(c){ cut++; break; } if(s.ram[0x201]>=0x80||s.ram[0]!=4){ die++; break; } } if(i==330) ok++; tot+=i; }
  printf("%5.1f%% cut %5.1f%% dead %5.1f%% mean %4ld digits %02X nymphs %d %s\n",100.0*ok/N,100.0*cut/N,100.0*die/N,tot/N,s0.ram[0x40],s0.ram[0x3ab],av[a]); fflush(stdout); free(m); } }
