// splice BASE.mov OUT.mov LEVEL0 BOARD.mov LAST: takes BASE from power-on up to the first frame of play of LEVEL0, then plays BOARD on every level up to LAST. Prints the frame at which play starts and the last dot, and stops at the first board that goes wrong.
#include "pm.h"
#define MX 4000000
static u8 b[MX][2],o[MX][2],w[100000][2];
int main(int c,char**v){ rom_load(); static M m; FILE*f=fopen(v[1],"rb"); int n=fread(b,2,MX,f); fclose(f); int L0=atoi(v[3]),LE=atoi(v[5]); f=fopen(v[4],"rb"); int nb=fread(w,2,100000,f); fclose(f); pm_reset(&m,0xCD);
 int st=0,k=0,lv=0,p0=0,ld=0,on=0,sc0=0,mil=0,ls=0; int q=-1; for(int i=0;i<MX;i++){ u8 a=0,d=0; if(!on){ if(i>=n) break; a=b[i][0]; d=b[i][1]; } else if(q>=0&&q<nb) a=w[q++][0];
  o[k][0]=a; o[k++][1]=d; pm_step(&m,a,d); int s=MB(&m,0x4E04),L=MB(&m,0x4E13)+1,sc=pm_score(&m,0); if(sc<ls-900000) mil++; ls=sc; sc+=mil*1000000;
  if(on&&ld==0&&MB(&m,0x4E0E)==244) ld=i;
  if(s==3&&st!=3&&MB(&m,0x4E00)==3&&L>=L0){ if(on) printf("   points %d, last dot after %d, period %d\n",sc-sc0,ld-p0,i-p0); if(on&&(L==lv||L>LE)){ printf(L==lv?"CAUGHT on level %d\n":"end before level %d\n",L); break; } printf("level %d play from frame %d score %d lives %d clock %02X %02X %02X %02X\n",L,i,sc,MB(&m,0x4E14),MB(&m,0x4C86),MB(&m,0x4C87),MB(&m,0x4C88),MB(&m,0x4C89)); on=1; q=0; lv=L; p0=i; ld=0; sc0=sc; } st=s; }
 f=fopen(v[2],"wb"); fwrite(o,2,k,f); fclose(f); printf("wrote %d frames\n",k); }
