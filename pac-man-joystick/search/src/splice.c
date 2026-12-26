// splice BASE LEVEL DONOR OUT: BASE with the inputs of LEVEL (first frame of play to the next level's first frame of play) taken from DONOR. Coins and start buttons of BASE stay.
#include "pm.h"
#include <string.h>
#include <stdlib.h>
#define MX 400000
static u8 a[MX][2],d[MX][2]; static int st(u8 (*b)[2],int n,int L){ static M m; pm_reset(&m,0xED); for(int i=0;i<n;i++){ pm_step(&m,b[i][0],b[i][1]); if(i>700&&MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3&&MB(&m,0x4E13)+1==L) return i+1; } return -1; }
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); int n=fread(a,2,MX,f); fclose(f); f=fopen(v[3],"rb"); int k=fread(d,2,MX,f); fclose(f); int L=atoi(v[2]),a0=st(a,n,L),a1=st(a,n,L+1),d0=st(d,k,L),d1=st(d,k,L+1); printf("level %d: base %d-%d, donor %d-%d\n",L,a0,a1,d0,d1); if(a0<0||a1<0||d0<0||d1<0) return 1; f=fopen(v[4],"wb"); fwrite(a,2,a0,f); fwrite(d+d0,2,d1-d0,f); fwrite(a+a1,2,n-a1,f); fclose(f); }
