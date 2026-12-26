// lastpush PREFIX DIP CACHE LV D0 EVENT:N...: width of the last push. Level LV play of each EVENT from the 60 natural starts of st60L's CACHE (coin D0+0..59); stick RIGHT from H = 0..14 frames before the energizer input on, held. Per start time: with which H the sum is wrong (+: gains, -: loses), and per H how many starts.
#include "pm.h"
#include <stdlib.h>
#include <string.h>
#define MX 400000
static u8 b[MX][2]; static M S[60],m,q,r; static int okd[60];
int main(int c,char**v){ rom_load(); int LV=atoi(v[4]); FILE*g=fopen(v[3],"rb"); if(!g||fread(okd,sizeof okd,1,g)!=1||fread(S,sizeof S,1,g)!=1) return 1; fclose(g);
 for(int a=6;a<c;a++){ char fn[400]; strcpy(fn,v[a]); char*z=strrchr(fn,':'); *z=0; int N=atoi(z+1),s=-1; FILE*f=fopen(fn,"rb"); if(!f) continue; int k=fread(b,2,MX,f); fclose(f); pm_reset(&m,0xED); for(int i=0;i<k;i++){ pm_step(&m,b[i][0],b[i][1]); if(i>700&&MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3&&MB(&m,0x4E13)==15){ s=i+1; break; } } if(s<0) continue;
  int up[15]={0},dn[15]={0},ev[15]={0},any=0; for(int d=0;d<60;d++){ if(!okd[d]) continue; q=S[d]; for(int i=0;i<N-14;i++) pm_step(&q,b[s+i][0]&15,0); char o[20]=""; int w=0; for(int H=0;H<15;H++){ r=q; int s0=0; for(int i=N-14;i<N+7;i++){ int x=i>=N-H?J_R:b[s+i][0]&15; if(i==N-1) s0=pm_score(&r,0); pm_step(&r,x,0); } int p=pm_score(&r,0)-s0; o[H]='.'; if(p==250) ev[H]++; else if(p==10050) o[H]='+',up[H]++,ev[H]++,w=1; else if(p==50) o[H]='-',dn[H]++,ev[H]++; else if(p<-5000) o[H]='X',dn[H]++,ev[H]++; else o[H]='o'; } any+=w; if(strpbrk(o,"+-X")) printf("  coin +%2d: %s\n",atoi(v[5])+d,o); }
  printf("%s: gain possible at %d starts; by H 0-14: gain",strrchr(fn,'/')?strrchr(fn,'/')+1:fn,any); for(int H=0;H<15;H++) printf(" %d",up[H]); printf("; loss"); for(int H=0;H<15;H++) printf(" %d",dn[H]); printf("; event kept"); for(int H=0;H<15;H++) printf(" %d",ev[H]); puts(""); } }
