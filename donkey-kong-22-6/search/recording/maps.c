// Rough walking-distance maps for the four screens, made by exploring the real game with all enemies erased every frame.
// Only a search heuristic: nothing in a movie depends on it being right. writes work/map<type>.bin ; no sound model needed here.
#include "dk.h"
#include "mk226.h"
#include "movie.h"
#define NN 32768
static u8*fs; // fine states seen: x,y, ladder, step counters, and for the elevator screen the time in steps of 16 frames mod 128
static u32 fine(M*m,int ty){ if(ty==3){ int l=G(m,0x6215)&1; return G(m,0x6203)>>1|(G(m,0x6205)>>1)<<7|l<<14|(l?(G(m,0x620F)&7)|(G(m,0x6222)&1)<<3:0)<<15|(m->frame>>4&7)<<19; } return G(m,0x6203)|G(m,0x6205)<<8|(G(m,0x6215)&1)<<16|(G(m,0x620F)&7)<<17|(G(m,0x6222)&1)<<20|(ty==3?(m->frame>>4&7)<<21:0); }
static inline int node(M*m){ return (G(m,0x6203)>>1)|((G(m,0x6205)>>1)<<7)|((G(m,0x6215)&1)<<14); }
static void clr(M*m){ for(int i=0;i<10;i++) G(m,0x6700+i*0x20)=0; for(int i=0;i<5;i++) G(m,0x6400+i*0x20)=0; for(int i=0;i<10;i++) G(m,0x6500+i*0x10)=0; for(int i=0;i<6;i++) G(m,0x65A0+i*0x10)=0; }
static int adv(M*m,int in){ m->in0=in; m->in2=0; clr(m); dk_frame(m); int g=G(m,0x600A); if(g==0x16) return 1; if(g!=0x0C||!G(m,0x6200)) return -1; return 0; }
typedef struct{ int a,b; short c; } E; static E*ed; static long ne,ce; static M*qs; static int*qn; static u8 cnt[NN]; static int D[NN+1];
static void edge(int a,int b,int c){ if(ne==ce){ ce=ce?ce*2:1<<20; ed=realloc(ed,ce*sizeof(E)); } ed[ne++]=(E){a,b,c}; }
static void relax(void){ for(int ch=1;ch;){ ch=0; for(long i=ne-1;i>=0;i--) if(D[ed[i].b]<1000000&&D[ed[i].b]+ed[i].c<D[ed[i].a]){ D[ed[i].a]=D[ed[i].b]+ed[i].c; ch=1; } } }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); int pos[5]={0,0,1,3,5}; long cap=150000; qs=malloc(cap*sizeof(M)); qn=malloc(cap*sizeof(int));
  for(int ty=1;ty<=4;ty++){ if(c>1&&atoi(v[1])!=ty) continue; ne=0; memset(cnt,0,sizeof cnt); long h=0,t=0; int st=0; fs=calloc(1<<25,1); for(int w=0;w<4;w++){ mk_start(&qs[t],5,pos[ty],w*7,0,0x80); qn[t]=node(&qs[t]); st=qn[t]; cnt[qn[t]]++; t++; } if(G(&qs[0],0x6227)!=ty) printf("type?? %d\n",G(&qs[0],0x6227));
    static const int A[8]={0,1,2,4,8,16,17,18};
    while(h<t){ M s=qs[h]; int a=qn[h]; h++; for(int k=0;k<8;k++){ M m=s; int f,r=0; for(f=0;f<4||((G(&m,0x6216)||G(&m,0x621E))&&f<160);f++){ r=adv(&m,(k>=5&&f)?A[k]&15:A[k]); if(r) break; } if(r<0) continue; int b=r?NN:node(&m); edge(a,b,r?f+1:f); if(r) continue; u32 fk=fine(&m,ty); if(!fs[fk]&&t<cap){ fs[fk]=1; if(cnt[b]<9) cnt[b]++; qs[t]=m; qn[t]=b; t++; } } }
    char fn[99]; sprintf(fn,"work/map%d.bin",ty); FILE*f=fopen(fn,"wb");
    if(ty<4){ for(int i=0;i<=NN;i++) D[i]=1000000; D[NN]=0; relax(); fwrite(D,4,NN,f); int nn=0; for(int i=0;i<NN;i++) nn+=D[i]<1000000; printf("type %d: %ld machines, %ld edges, %d nodes reach the goal, from the start %d frames\n",ty,t,ne,nn,D[st]); int yl=128,xl=0; for(int i=0;i<NN;i++) if(cnt[i]&&((i>>7)&127)<yl){ yl=(i>>7)&127; xl=i&127; } printf("  highest place %02x %02x\n",xl*2,yl*2); }
    else for(int r=0;r<8;r++){ // rivet r = 2*row+side, row 0 on top; standing height of row k is 0x50+0x28*k
      static const int fy[4]={0x50,0x78,0xA0,0xC8}; int x=r&1?0xB3:0x4B; for(int i=0;i<=NN;i++) D[i]=1000000; int g=0; for(int i=0;i<NN;i++) if(!(i>>14)&&cnt[i]){ int nx=(i&127)*2,ny=((i>>7)&127)*2; if(abs(nx-x)<=2&&abs(ny-fy[r>>1])<=2){ D[i]=0; g++; } } relax(); fwrite(D,4,NN,f); printf("rivet %d: %d target nodes, from the start %d frames\n",r,g,D[st]); }
    fclose(f); } }
