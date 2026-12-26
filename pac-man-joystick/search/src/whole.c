// whole DIP HEAD L PERFECT OUT: a whole game. HEAD: a movie from power-on to the first play frame of level L or later (its inputs are used up to there); from then on every level L..256 takes the inputs of the same level in PERFECT (from its first play frame to the next level's; level 256 to its end). Own emulator, nothing poked. Prints the score at every 16th level start and at the end.
#include "pm.h"
#include <stdlib.h>
#include <string.h>
#define MX 3000000
#define PLAY(m) (MB(m,0x4E00)==3&&MB(m,0x4E04)==3)
static u8 h[MX][2],p[MX][2],o[MX][2]; static int at[260]; static M m; static int rd(const char*f,u8 b[][2]){ FILE*x=fopen(f,"rb"); int n=fread(b,2,MX,x); fclose(x); return n; }
int main(int c,char**v){ setlinebuf(stdout); rom_load(); int dip=strtol(v[1],0,16),nh=rd(v[2],h),L0=atoi(v[3]),np=rd(v[4],p); pm_reset(&m,0xED); int L=0; for(int i=0;i<np;i++){ pm_step(&m,p[i][0],p[i][1]); int l=MB(&m,0x4E13)+1; if(i>700&&PLAY(&m)&&l==L+1){ L=l; at[L]=i+1; } } printf("perfect: %d frames, levels to %d, score counter %d\n",np,L,pm_score(&m,0)); int top=L;
 pm_reset(&m,dip); L=0; int n=0,go=0,k=0,ls=0,top6=0; long tot=0; for(int i=0;i<MX;i++){ int x=0,y=0; if(!go){ if(i<nh) x=h[i][0],y=h[i][1]; } else { int e=L<top?at[L+1]:np; if(at[L]+k<e) x=p[at[L]+k][0]&15; else if(L==top) break; k++; } o[n][0]=x; o[n++][1]=y; pm_step(&m,x,y); int s=pm_score(&m,0); if(i>2000&&s<ls-500000) tot+=1000000; ls=s; int l=MB(&m,0x4E13)+1; if(i>700&&PLAY(&m)&&l==L+1){ L=l; if(l>=L0) go=1,k=0; if(l<=18||l%32==0) printf("level %d from input %d: score %ld lives %d\n",l,i+1,tot+s,MB(&m,0x4E14)); } if(go&&k>200000){ printf("stuck on level %d\n",L); break; } }
 FILE*f=fopen(v[5],"wb"); fwrite(o,2,n,f); fclose(f); printf("END %d inputs, score %ld (counter %d), level %d, lives %d, state %d %d\n",n,tot+ls,ls,L,MB(&m,0x4E14),MB(&m,0x4E00),MB(&m,0x4E04)); }
