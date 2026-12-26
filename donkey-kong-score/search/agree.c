// agree MOVIE FROM STEP : how often do the open settings (XW, NM, HV) give the same game? From the state at every STEP-th frame of the movie (played in the setting of the environment) each of the 12
// settings plays the next frames with the same inputs; counted: work RAM 6000-6AFF and video RAM equal to the first setting's after EACH frame up to 16, 64, 256, 1024 frames
#include "dk.h"
#include "movie.h"
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); long F=atol(v[2]),S=atol(v[3]); static u8 in[4000000][2]; long n=fread(in,2,2000000,f); static M r; dk_reset(&r,0x80); static const int L[4]={16,64,256,1024}; long ok[12][4]={0},N=0;
  for(long i=0;i<n;i++){ if(i>=F&&(i-F)%S==0&&i+1024<n){ N++; static M a[12]; int al[12]; for(int s=0;s<12;s++){ a[s]=r; al[s]=1; } for(int k=0;k<1024;k++){ int any=0; for(int s=0;s<12;s++){ if(!al[s]) continue; if(s>0) any=1; setting(2+s%3,1+(s/3)%2,s<6?304:288); mv_fr(&a[s],0,in[i+k][0],in[i+k][1]); if(s&&(memcmp(a[s].ram,a[0].ram,0xB00)||memcmp(a[s].vid,a[0].vid,0x400))) al[s]=0; }
        for(int q=0;q<4;q++) if(k+1==L[q]) for(int s=0;s<12;s++) ok[s][q]+=al[s]; if(!any) break; } setting0(); }
    mv_fr(&r,0,in[i][0],in[i][1]); }
  printf("%ld starts; share that stays equal to XW 2 NM 1 HV 304 for 16, 64, 256, 1024 frames\n",N); for(int s=0;s<12;s++) printf("XW %d NM %d HV %d: %5.1f %% %5.1f %% %5.1f %% %5.1f %%\n",2+s%3,1+(s/3)%2,s<6?304:288,100.*ok[s][0]/N,100.*ok[s][1]/N,100.*ok[s][2]/N,100.*ok[s][3]/N); return 0; }
