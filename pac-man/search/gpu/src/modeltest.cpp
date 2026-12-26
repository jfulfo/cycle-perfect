// play.h (on the processor) against model2.h: states from a movie, random plays, all bytes of the state.   usage: modeltest MOVIE STATES PLAYS FRAMES
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "play.h"
#include "conv.h"
static int mine(S&s,const Tab&T,u32 seed,int frames,int*n){ u32 r=seed; int gr=rnd(r)&15,d=2; Ev e; for(int f=0;f<frames;f++){ if(f%4==0) d=policy(s,&T,d,gr,r); if(step(s,&T,d,e)){ *n=f+1; return 1; } } *n=frames; return 0; }
int main(int c,char**v){ o_init(); if(o_size()!=sizeof(G)){ puts("G has another size"); return 1; } int NS=atoi(v[2]),NP=atoi(v[3]),FR=atoi(v[4]); long tot=0,plays=0,dead=0,refused=0; int fr=1000,states=0; u32 q=12345; static G base[300]; static bool hb[300]; double to=0,tm=0; long ft=0;
  for(;states<NS;states++){ static G g0,g,h; int L=o_movie(v[1],fr,0,&fr,&g0); if(!L) break; if(!hb[L]){ base[L]=g0; hb[L]=true; } fr+=1+(q=q*1664525u+1013904223u)%3000; static S s0,s; static Tab T; if(!toS(g0,s0)){ refused++; continue; } G b=g0; for(int a=0;a<0x400;a++) if(base[L].t[a]==0x10||base[L].t[a]==0x14) b.t[a]=base[L].t[a]; mktab(T,b); toG(s0,g0,g); if(memcmp(&g,&g0,sizeof g)){ puts("conversion is not faithful"); return 1; }
    for(int p=0;p<NP;p++){ u32 seed=(states*1000003u+p*7919u)|1; int n1,n2; g=g0; s=s0; int a=o_play(&g,seed,FR,&n1),b2=mine(s,T,seed,FR,&n2); toG(s,g0,h); tot+=n1; plays++; dead+=a; if(a!=b2||n1!=n2||memcmp(&g,&h,sizeof g)){ printf("DIFFERENT: level %d frame %d play %d: dead %d/%d after %d/%d;",L,fr,p,a,b2,n1,n2); for(size_t i=0;i<sizeof g;i++) if(((u8*)&g)[i]!=((u8*)&h)[i]) printf(" %03zX:%02X/%02X",i,((u8*)&g)[i],((u8*)&h)[i]); puts(""); return 1; } }
    if(states%50==0){ long t; to+=o_speed(&g0,77,FR,400,&t); ft+=t; struct timespec x,y; clock_gettime(CLOCK_THREAD_CPUTIME_ID,&x); for(int i=0;i<400;i++){ s=s0; int n; mine(s,T,77+i*2654435761u|1,FR,&n); } clock_gettime(CLOCK_THREAD_CPUTIME_ID,&y); tm+=y.tv_sec-x.tv_sec+(y.tv_nsec-x.tv_nsec)*1e-9; } }
  printf("%d states, %ld plays, %ld frames equal in every byte; %ld plays ended with a caught Pac-Man; %ld states refused\none thread: model2.h %.2f M frames/s, play.h %.2f M\n",states,plays,tot,dead,refused,ft/to/1e6,ft/tm/1e6); }
