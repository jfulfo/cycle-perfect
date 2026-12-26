// steer FILE FROM TO STEP CAP: for states along a movie, all inputs of the next 32 frames, frame by frame (exact duplicates of the machine merged):
// is there an input that keeps Jumpman alive and lets no barrel go? "none" is exhaustive when the cap was never reached.
#ifndef FIXED // -DFIXED: the fixed-wait model (DMA wait always 8n+4 cycles, no sound processor)
#define WITH_SND
#endif
#include "dk.h"
#include "movie.h"
static inline u64 rd8(const void*p){ u64 x; memcpy(&x,p,8); return x; } // not *(u64*)p: the compiler may then drop writes before it
static u64 hs(M*m){ u8*p=(u8*)m; u64 h=1469598103934665603ull; for(size_t i=0;i+8<=sizeof(M);i+=8){ h=(h^rd8(p+i))*0x9E3779B97F4A7C15ull; h^=h>>29; } return h; }
static const int INP[]={0,1,2,4,8,16,17,18,5,6,9,10}; static int nin=12;
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); int A=atoi(v[2]),B=atoi(v[3]),S=atoi(v[4]),CAP=atoi(v[5]); static M m; dk_reset(&m,0x80); u8 b[2]; int n=0; M*a=malloc((long)CAP*nin*sizeof(M)),*z=malloc((long)CAP*nin*sizeof(M)); u64*h=malloc(CAP*nin*8L);
  int R[2][3]={0}; long ph[2][32][2]={0}; while(fread(b,1,2,f)==2&&n<B){ mv_fr(&m,0,b[0],b[1]); n++; if(n<A||(n-A)%S) continue; int T=G(&m,0x62B1),air=G(&m,0x6216)!=0,fc=G(&m,0x601A)&31; a[0]=m;
    // states on the movie always have a way (the movie itself); RND=1 leaves it first by 5..40 frames of random play that neither dies nor lets a barrel go
    if(getenv("RND")){ int ok=0,k=0; for(int y=0;y<300&&!ok;y++){ a[0]=m; k=5+rand()%36; ok=1; for(int q=0,in=0;q<k&&ok;q++){ if(rand()%4==0||q==0) in=INP[rand()%nin]; a[0].in0=in; a[0].in2=0; dk_frame(&a[0]); if(G(&a[0],0x62B1)<T||!G(&a[0],0x6200)||G(&a[0],0x600A)!=0x0C) ok=0; } } if(!ok) continue; a[0].in0=0; air=G(&a[0],0x6216)!=0; fc=G(&a[0],0x601A)&31; }
    M a0=a[0]; int na=1,cut=0,t; 
    for(t=0;t<32&&na;t++){ int nz=0; for(int i=0;i<na;i++){ int gr=!G(&a[i],0x6216); int k=gr?nin:(G(&a[i],0x6214)>=0x11&&G(&a[i],0x6214)<=0x14?2:1); for(int q=0;q<k;q++){ M*y=&z[nz]; *y=a[i]; y->in0=INP[q]; y->in2=0; dk_frame(y); if(G(y,0x62B1)<T||!G(y,0x6200)||G(y,0x600A)!=0x0C) continue; y->in0=0; u64 x=hs(y); int d=0; for(int w=0;w<nz;w++) if(h[w]==x){ d=1; break; } if(d) continue; h[nz++]=x; } }
      if(nz>CAP){ cut=1; for(int i=0;i<CAP;i++){ int j=i+(rand()%(nz-i)); if(j!=i){ static M tt; tt=z[i]; z[i]=z[j]; z[j]=tt; } } nz=CAP; } M*x=a;a=z;z=x; na=nz; }
    int r=na?0:cut?2:1; R[air][r]++; ph[air][fc][r!=0]++; if(r) printf("frame %d %s fc&1F %02x air frame %02x J %02x,%02x D%d: no way out after %d frames%s\n",n,air?"in the air":"on the ground",fc,air?G(&a0,0x6214):0,G(&a0,0x6203),G(&a0,0x6205),G(&a0,0x6380),t,cut?" (not exhaustive)":""); }
  for(int q=0;q<2;q++) printf("%s: a way exists %d, none at all %d, not found (cap reached) %d\n",q?"in the air":"on the ground",R[q][0],R[q][1],R[q][2]); }
