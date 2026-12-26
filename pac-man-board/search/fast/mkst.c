// mkst PERFECT LEVEL EVREC OUT: no waits, ED: PERFECT up to the first play frame of LEVEL, then the event record's stick. Prints dots, score.
#include "pm.h"
#include <string.h>
#define MX 4000000
static u8 p[MX][2],e[20000]; static M m;
int main(int c,char**v){ rom_load(); W_on=0; FILE*f=fopen(v[1],"rb"); int n=fread(p,2,MX,f); fclose(f); int LV=atoi(v[2]); pm_reset(&m,0xED); int i=0; for(;i<n;i++){ pm_step(&m,p[i][0],p[i][1]); if(i>700&&MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3&&MB(&m,0x4E13)+1==LV) break; } i++; f=fopen(v[3],"rb"); int h[4]; char nm[120]; fread(nm,120,1,f); fread(h,4,4,f); fread(e,1,h[3],f); fclose(f); int s0=pm_score(&m,0); for(int k=0;k<h[3];k++){ p[i][0]=e[k]; p[i][1]=0; pm_step(&m,p[i][0],0); i++; if(k==h[1]-2) printf("before %d ",pm_score(&m,0)); } printf("%s: start %d now %d dots %d state %d frames %d\n",nm,s0,pm_score(&m,0),MB(&m,0x4E0E),MB(&m,0x4E04),i); f=fopen(v[4],"wb"); fwrite(p,2,i,f); fclose(f); }
