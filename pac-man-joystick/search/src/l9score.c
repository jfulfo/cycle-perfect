// l9score MOVIE...: score at the first play frame of every level up to 9 (own emulator, power-on, switches CD)
#include "pm.h"
#include <stdlib.h>
static u8 b[400000][2]; int main(int c,char**v){ setlinebuf(stdout); rom_load(); static M m; for(int a=1;a<c;a++){ FILE*f=fopen(v[a],"rb"); if(!f) continue; int n=fread(b,2,400000,f),L=0; fclose(f); if(n<5000) continue; char o[400]=""; int k=0; pm_reset(&m,0xCD); for(int i=0;i<n&&i<62000;i++){ pm_step(&m,b[i][0],b[i][1]); int l=MB(&m,0x4E13)+1; if(i>700&&MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3&&l==L+1){ L=l; k+=sprintf(o+k," %d",pm_score(&m,0)); if(L==9) break; } if(i>3000&&L==0) break; } if(L>1) printf("%s:%s\n",v[a],o); } }
