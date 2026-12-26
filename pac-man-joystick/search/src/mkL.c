// mkL PREFIX DIP LV D H EVENT N OUT [TAIL]: writes one natural game: power-on, one coin at input 720+D, one player, the joystick of PREFIX on levels 1..LV-1, then on level LV the joystick of EVENT's level 16, stick right for the last H frames before the energizer input N, and TAIL (90) frames more. Nothing else is pressed. Prints the score before and after.
#include "pm.h"
#include <stdlib.h>
#define MX 400000
#define PLAY(m) (MB(m,0x4E00)==3&&MB(m,0x4E04)==3)
static u8 p[MX][2],b[MX][2]; static u8*seg[40]; static int len[40]; static M m;
int main(int c,char**v){ rom_load(); int dip=strtol(v[2],0,16),LV=atoi(v[3]),D=720+atoi(v[4]),H=atoi(v[5]),N=atoi(v[7]),tail=c>9?atoi(v[9]):90; FILE*f=fopen(v[1],"rb"); int n=fread(p,2,MX,f); fclose(f); f=fopen(v[6],"rb"); int k=fread(b,2,MX,f),s=-1; fclose(f);
 pm_reset(&m,0xED); for(int i=0;i<k;i++){ pm_step(&m,b[i][0],b[i][1]); if(i>700&&PLAY(&m)&&MB(&m,0x4E13)==15){ s=i+1; break; } } if(s<0) return 1;
 int at[40]={0},L=0; pm_reset(&m,0xED); for(int i=0;i<n;i++){ pm_step(&m,p[i][0],p[i][1]); int l=MB(&m,0x4E13)+1; if(i>700&&PLAY(&m)&&l==L+1&&l<=LV){ L=l; at[L]=i+1; if(L==LV) break; } } if(L<LV) return 2;
 for(int l=1;l<LV;l++){ len[l]=at[l+1]-at[l]; seg[l]=(u8*)malloc(len[l]); for(int i=0;i<len[l];i++) seg[l][i]=p[at[l]+i][0]&15; }
 f=fopen(v[8],"wb"); pm_reset(&m,dip); L=0; int q=0; long i=0; for(;;i++){ int a=i-D; u8 u[2]={0,0}; if(a>=0&&a<4) u[0]|=COIN1; if(a>=28&&a<34) u[1]=0x20; if(L&&q<len[L]) u[0]|=seg[L][q++]; fwrite(u,2,1,f); pm_step(&m,u[0],u[1]); int l=MB(&m,0x4E13)+1; if(i>D&&PLAY(&m)&&l==L+1){ L=l; q=0; printf("level %d from input %ld, score %d\n",L,i+1,pm_score(&m,0)); if(L==LV) break; } if(i>300000) return 3; }
 long s0=i+1; int a=0; for(int g=0;g<N+tail;g++){ u8 u[2]={(u8)((s+g<k?b[s+g][0]:b[k-1][0])&15),0}; if(g>=N-H&&g<N+7) u[0]=J_R; if(g==N-1) a=pm_score(&m,0); fwrite(u,2,1,f); pm_step(&m,u[0],0); if(g==N+6) printf("energizer input %ld: score %d -> %d\n",s0+N-1,a,pm_score(&m,0)); } fclose(f); printf("%s: %ld inputs\n",v[8],s0+N+tail); }
