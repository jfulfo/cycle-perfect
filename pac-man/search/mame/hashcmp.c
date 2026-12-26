// hashcmp MOVIE HASHFILE: per-frame RAM hashes of our emulator against those written by MAME (mame/hash.lua); finds the constant frame offset itself.
// Three parts: game variables 4D00-4E8F, screen 4000-47FF, rest 4C00-4CFF + 4E90-4FAF. The stack 4FB0-4FEF is NOT compared.
#include "pm.h"
static u64 H(M*m,int a,int b){ u64 h=0,w; for(int i=a;i<b;i+=8){ memcpy(&w,m->mem+i,8); h=(h*1000003+w)&0x7fffffffffffffffULL; } return h; }
static u64 a[9000000][3],b[9000000][3];
int main(int c,char**v){ rom_load(); static M m; pm_reset(&m,0xED); FILE*f=fopen(v[1],"rb"),*g=fopen(v[2],"rb"); long n=0; u8 z[2]; while(fread(z,1,2,f)==2){ pm_step(&m,z[0],z[1]); a[n][0]=H(&m,0xd00,0xe90); a[n][1]=H(&m,0,0x800); a[n++][2]=H(&m,0xe90,0xfb0)^H(&m,0xc00,0xd00); }
  long k=fread(b,24,9000000,g); int bo=0; long best=-1; for(int o=-4;o<=4;o++){ long e=0; for(long i=300;i<n&&i<6000;i++) if(i+o>=0&&i+o<k&&a[i][0]==b[i+o][0]) e++; if(e>best){ best=e; bo=o; } }
  const char*nm[3]={"game variables","screen","rest"}; for(int q=0;q<3;q++){ long bad=0,first=-1,cmp=0,run=0,mx=0,last=-1; for(long i=0;i<n;i++) if(i+bo>=0&&i+bo<k){ cmp++; if(a[i][q]!=b[i+bo][q]){ bad++; last=i; if(first<0) first=i; if(++run>mx) mx=run; } else run=0; } printf("  %-14s %ld frames compared, %ld differ, first %ld, last %ld, longest run %ld\n",nm[q],cmp,bad,first,last,mx); }
  printf("  offset %d; our score %d lives %d level %d\n",bo,pm_score(&m,0),MB(&m,0x4E14),MB(&m,0x4E13)+1); return 0; }
