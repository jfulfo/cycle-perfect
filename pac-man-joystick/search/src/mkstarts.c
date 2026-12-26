// mkstarts OUT LEVELS(e.g. 5,7,8) NSHIFT SEED MOVIE...: machine states at the first frame of play of the wanted levels, natural: each movie is played with a random number (0-719) of idle frames put in before the coin.
// Record: int level, int movie, int shift, int frames, M. For the tolerance test: other earlier levels, other clock, other phase of the waiting loop. Local only (contains no ROM, but never commit).
#include "pm.h"
#define MX 400000
static u8 b[MX][2];
int main(int c,char**v){ rom_load(); FILE*o=fopen(v[1],"wb"); char*w=v[2]; int mask[257]={0},hi=0; for(char*q=strtok(strdup(w),",");q;q=strtok(0,",")){ int l=atoi(q); mask[l]=1; if(l>hi) hi=l; } int NS=atoi(v[3]); srand(atoi(v[4])); int tot=0;
  for(int a=5;a<c;a++){ FILE*f=fopen(v[a],"rb"); if(!f) continue; int n=fread(b,2,MX,f); fclose(f); int k0=0; while(k0<n&&!(b[k0][0]&0xE0)) k0++; for(int s=0;s<NS;s++){ int sh=rand()%720; static M m; pm_reset(&m,0xC9); int done[257]={0}; for(int i=0;i<n+sh;i++){ int j=i<k0?i:i<k0+sh?-1:i-sh; pm_step(&m,j<0?0:b[j][0],j<0?0:b[j][1]); if(i>300&&MB(&m,0x4E00)==3&&MB(&m,0x4E04)==3){ int L=MB(&m,0x4E13)+1; if(mask[L]&&!done[L]&&MB(&m,0x4E0E)==0){ done[L]=1; int h[4]={L,a-5,sh,i+1}; fwrite(h,4,4,o); fwrite(&m,sizeof m,1,o); tot++; if(L==hi) break; } if(L>hi) break; } } } fflush(o); } printf("%d starts, %zu bytes each\n",tot,sizeof(M)); }
