// randp CACHE PUSHES N TRIALS MODE SD SEED [EXSD]: a person's play, exact emulator. PUSHES "k dir a b": push k comes anywhere in its window (input index a..b, held until the next push). Start: one of the 60 natural starts of CACHE at random. The last push RIGHT comes 1..9 frames before the energizer input N at random.
// MODE 0: each push uniform in its window. MODE 1: aimed at the middle of the window with a normal error of SD frames. The pushes with a window of 1 frame: exact, or with EXSD their own normal error.
// Prints how often the event is reached, the fruit eaten and what the sum did.
#include "pm.h"
#include <stdlib.h>
#include <string.h>
#include <math.h>
static M S[60],m; static int okd[60]; static double u(){ return (rand()+0.5)/(RAND_MAX+1.0); } static double g(){ return sqrt(-2*log(u()))*cos(6.283185307*u()); }
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); if(!f||fread(okd,sizeof okd,1,f)!=1||fread(S,sizeof S,1,f)!=1) return 1; fclose(f); int a[200],b[200],n=0,k; char d[200][8]; f=fopen(v[2],"r"); while(fscanf(f,"%d %7s %d %d",&k,d[n],&a[n],&b[n])==4) n++; fclose(f); int N=atoi(v[3]),T=atoi(v[4]),mode=atoi(v[5]); double sd=atof(v[6]),ex=c>8?atof(v[8]):0; srand(atoi(v[7]));
 int ev=0,fr=0,up=0,dn=0,ok=0,dead=0,big=0; for(int t=0;t<T;t++){ int s=rand()%60; while(!okd[s]) s=rand()%60; m=S[s]; int at[201]; for(int i=0;i<n;i++){ double x; int lo=a[i]<0?0:a[i]; if(a[i]==b[i]) x=a[i]+(ex>0?g()*ex:0); else if(mode==0) x=lo+u()*(b[i]-lo+1)-0.5; else x=(lo+b[i])/2.0+g()*sd; at[i]=(int)floor(x+0.5); if(i&&at[i]<=at[i-1]) at[i]=at[i-1]+1; } at[0]=0; at[n]=N-1-rand()%9; if(at[n]<=at[n-1]) at[n]=at[n-1]+1;
  int j=-1,s0=0,l0=MB(&m,0x4E14),st=pm_score(&m,0),x=0,de=0,dt=0; for(int i=0;i<N+7;i++){ while(j<n&&at[j+1]<=i){ j++; const char*q=j==n?"right":d[j]; x=q[0]=='u'?J_U:q[0]=='l'?J_L:q[0]=='r'?J_R:J_D; } if(i==N-1) s0=pm_score(&m,0),dt=MB(&m,0x4E0E); pm_step(&m,x,0); if(MB(&m,0x4DA5)){ de=1; break; } } if(de){ dead++; continue; } int p=pm_score(&m,0)-s0; int e=(p==250||p==50||p==10050||p==-9750); if(!e) continue; ev++; int fe=s0-st>=3000; fr+=fe; if(p==10050) up++; else if(p==50) dn++; else if(p==250) ok++; else big++; }
 printf("%d tries: caught %d, event %d (first fruit eaten %d), +9,800: %d, +50 only: %d, right: %d, -10,000: %d\n",T,dead,ev,fr,up,dn,ok,big); }
