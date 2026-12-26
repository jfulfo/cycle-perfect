// build_nc BASE GAME OUT: whole perfect game with one coin before the start and none later, from tested parts, nothing poked:
// BASE (ends at the first frame of play of level 15), level 15 with the inputs of GAME's level 16, levels 16-255 with GAME's own inputs, level 256 with GAME's turns, the last turn repeated while lives are left.
// Every level's points are checked against the full value.
#include "pm.h"
#define MX 2600000
static u8 a[MX][2],g[MX][2],o[MX][2]; static int S[300],E[300],T[20],TE[20],nt; static M m; static int w; static const int FV[20]={0,100,300,500,500,700,700,1000,1000,2000,2000,3000,3000,5000,5000,5000,5000,5000,5000,5000};
static int play(M*x){ return MB(x,0x4E00)==3&&MB(x,0x4E04)==3; } static void st(u8 p,u8 q){ o[w][0]=p; o[w][1]=q; pm_step(&m,p,q); w++; }
int main(int c,char**v){ rom_load(); setbuf(stdout,0); FILE*f=fopen(v[1],"rb"); int na=fread(a,2,MX,f); fclose(f); f=fopen(v[2],"rb"); int ng=fread(g,2,MX,f); fclose(f);
 pm_reset(&m,0xED); int wp=0,cur=0; for(int i=0;i<ng;i++){ pm_step(&m,g[i][0],g[i][1]); int p=play(&m),l=MB(&m,0x4E13)+1; if(p&&!wp){ if(l==256){ T[nt++]=i+1; } else if(!S[l]) { S[l]=i+1; cur=l; } } if(!p&&wp){ if(l==256&&nt) TE[nt-1]=i+1; else if(cur&&!E[cur]) E[cur]=i+1; } wp=p; } printf("source game: %d turns on level 256\n",nt);
 int c1=-1; for(int i=0;i<na;i++) if(i>1000&&(a[i][0]&~15||a[i][1])) c1=i; if(c1>=0){ printf("BASE has coin or start inputs late (entry %d), refused\n",c1); return 1; } pm_reset(&m,0xED); 
 for(int i=0;i<na;i++) st(a[i][0],a[i][1]);
 printf("start of level %d: score %d, lives %d, entry %d, play %d\n",MB(&m,0x4E13)+1,pm_score(&m,0),MB(&m,0x4E14),w,play(&m)); if(MB(&m,0x4E13)!=14||!play(&m)) return 1;
 for(int L=15;L<256;L++){ int src=L==15?16:L,s0=pm_score(&m,0),full=2600+2*FV[L>19?19:L]+((L<17||L==18)?12000:0),l0=MB(&m,0x4E14); for(int i=S[src];i<E[src];i++) st(g[i][0]&15,0); int k=0; while(!play(&m)&&k++<4000) st(0,0); int d=(pm_score(&m,0)-s0+10000000)%1000000; if(d!=full||MB(&m,0x4E13)!=L||MB(&m,0x4E14)!=l0){ printf("level %d: +%d instead of %d, now level %d, lives %d\n",L,d,full,MB(&m,0x4E13)+1,MB(&m,0x4E14)); return 1; } if(L<20) printf("level %d: +%d, score %d\n",L,d,pm_score(&m,0)); }
 printf("start of level 256: score digits %d, lives %d, entry %d\n",pm_score(&m,0),MB(&m,0x4E14),w); int s1=pm_score(&m,0); for(int t=0;t<12;t++){ int r=t<nt?t:nt-1,s0=pm_score(&m,0); for(int i=T[r];i<TE[r];i++) st(g[i][0]&15,0); int k=0; while(!play(&m)&&MB(&m,0x4E00)==3&&k++<4000) st(0,0); printf("  turn %d: +%d, dots %d, lives %d\n",t+1,pm_score(&m,0)-s0,MB(&m,0x4E0E),MB(&m,0x4E14)); if(MB(&m,0x4E00)!=3) break; } for(int i=0;i<60;i++) st(0,0);
 int late=0; for(int i=0,on=0;i<w;i++) if(o[i][0]&~15){ if(!on) late++; on=1; } else on=0; printf("END: level 256 +%d, score digits %06d, %d entries, coins %d\n",pm_score(&m,0)-s1,pm_score(&m,0),w,late); f=fopen(v[3],"wb"); fwrite(o,2,w,f); fclose(f); }
