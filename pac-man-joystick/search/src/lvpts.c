// lvpts MOVIE...: points made on each level (score at the next level's start less the score at its own), first 16 levels, and the input number of each level's start
#include "pm.h"
#include <string.h>
static u8 b[3000000][2]; int main(int c,char**v){ setlinebuf(stdout); rom_load(); for(int a=1;a<c;a++){ static M m; FILE*f=fopen(v[a],"rb"); int n=fread(b,2,3000000,f); fclose(f); pm_reset(&m,0xED); int L=0,s0=0,i0=0; const char*z=strrchr(v[a],'/'); printf("%s:",z?z+1:v[a]); for(int i=0;i<n&&L<16;i++){ pm_step(&m,b[i][0],b[i][1]); if(i>700&&MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3&&MB(&m,0x4E13)+1!=L){ int s=pm_score(&m,0); if(L) printf(" %d:%d", L,s-s0); L=MB(&m,0x4E13)+1; s0=s; i0=i+1; if(L==16) printf(" | 16 starts at %d, input %d, lives %d",s,i0,MB(&m,0x4E14)); } } puts(""); } }
