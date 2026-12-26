// bluetime MOVIE FROM TO : for each energizer on those levels, the largest value of the blue counter (4DCB, 16 bits) in the 5 frames after it
#include "pm.h"
#define MX 2600000
static u8 b[MX][2]; static M m; int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); int n=fread(b,2,MX,f),A=atoi(v[2]),B=atoi(v[3]); fclose(f); pm_reset(&m,0xED); int ld=0; for(int i=0;i<n;i++){ int s=pm_score(&m,0),h=MB(&m,0x4DCB)|MB(&m,0x4DCC)<<8; pm_step(&m,b[i][0],b[i][1]); int L=MB(&m,0x4E13),g=MB(&m,0x4DCB)|MB(&m,0x4DCC)<<8; if(i>900&&L>B) break; if(L>=A&&i>900&&g!=h&&g>h) printf("level %d entry %d: blue counter %d\n",L,i,g); } }
