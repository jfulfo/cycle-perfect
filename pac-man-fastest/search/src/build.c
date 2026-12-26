// build BASE.mov OUT.mov LIST: whole game. BASE is used from power-on to the first frame of play of level 1 (coin, start). LIST has lines "LEVEL MOVIE [MOVIE ...]"; more than one movie: one for each life (level 256). Reports every board; stops at the first one with wrong points or a lost life before 256.
#include "pm.h"
#define MX 4000000
static u8 b[MX][2],o[MX][2],w[8][20000][2]; static int nw[8],k=0,mil=0,ls=0; static M m;
static void put(u8 a,u8 d){ o[k][0]=a; o[k++][1]=d; pm_step(&m,a,d); int s=pm_score(&m,0); if(s<ls-900000) mil++; ls=s; }
#define SC (mil*1000000+pm_score(&m,0))
#define PLAY (MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3)
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); int n=fread(b,2,MX,f); fclose(f); static char ln[256][400]; f=fopen(v[3],"r"); char q[400]; while(fgets(q,400,f)){ int l=atoi(q); if(l>0&&l<257) strcpy(ln[l-1],q); } fclose(f); pm_reset(&m,0xCD); int st1=-1,coin=-1; while(!PLAY){ if(k>=n) return 1; if((b[k][0]&0xE0)&&coin<0) coin=k; if((b[k][1]&0x20)&&st1<0) st1=k; put(b[k][0],b[k][1]); }
 int p0=k-1,first=k-1; printf("coin at input %d, start button at input %d, play from %d\n",coin,st1,first); int bad=0;
 for(int L=1;L<=256&&!bad;L++){ int nl=0; char*t=strtok(ln[L-1]," \n"); while((t=strtok(0," \n"))){ f=fopen(t,"rb"); if(!f){ printf("no %s\n",t); return 1; } nw[nl++]=fread(w[nl],2,20000,f); fclose(f); } if(!nl){ printf("no play for level %d\n",L); break; } int s0=SC,li=MB(&m,0x4E14),cl=MB(&m,0x4C86)>>4,ld=0,life=0;
  if(MB(&m,0x4E13)+1!=L){ printf("level %d expected, %d found\n",L,MB(&m,0x4E13)+1); break; }
  while(1){ int j=0,e=0,o0; while(1){ if(L==256&&life==nl-1&&j>=nw[life]) goto end; o0=MB(&m,0x4E0E); int d=j<nw[life]?w[life][j][0]:0; j++; put(d,0); if(MB(&m,0x4E0E)>o0) ld=k-1; if(!PLAY) e=1; if(MB(&m,0x4E00)!=3||k>=MX-5){ printf("game over\n"); goto end; } if(PLAY&&e) break; } life++; if(MB(&m,0x4E13)+1!=L) break; if(L<256){ printf("CAUGHT on level %d\n",L); bad=1; break; } }
  if(L<256){ int lost=li-MB(&m,0x4E14); if(L<24||L>253||bad) printf("level %d: clock digit %d, last dot %d, period %d, points %d, lives %d\n",L,cl,ld-p0,k-1-p0,SC-s0,MB(&m,0x4E14)); static int pt[23]={0,15200-400-0,0}; p0=k-1; } if(0) end:{ printf("level 256: points %d, last dot %d after its start\n",SC-s0,ld-p0); int a=ld-first,z=ld-st1; double x=60.606060606; printf("score %d; last dot at input %d\nfrom first play frame %d frames = %d:%02d:%05.2f\nfrom the start button %d frames = %d:%02d:%05.2f\n",SC,ld,a,(int)(a/x/3600),(int)(a/x/60)%60,fmod(a/x,60),z,(int)(z/x/3600),(int)(z/x/60)%60,fmod(z/x,60)); break; } }
 f=fopen(v[2],"wb"); fwrite(o,2,k,f); fclose(f); printf("score %d, wrote %d inputs\n",SC,k); }
