// Plays the game screen by screen from power-on with a beam search on the emulator that matches MAME 0.289 (sound model included).
// Nothing is poked unless a level is given. State is saved after every screen: DIR/NNN.in is the whole movie from power-on to the
// first play frame of the next screen (best root), DIR/log.txt one line per screen. Restart: continues from the highest NNN.
// usage: climb DIR THREADS COIN MAXSCREENS [LEVEL LISTPOS]   (LEVEL 0 = no poke)
#ifndef FIXED // -DFIXED: fixed-wait model, no sound processor
#define WITH_SND
#endif
#include <omp.h>
#include <time.h>
#include "dk.h"
#include "movie.h"
#define NN 32768
#define STEP 4
static const u8 ACT[8][STEP]={{0,0,0,0},{1,1,1,1},{2,2,2,2},{4,4,4,4},{8,8,8,8},{16,0,0,0},{17,1,1,1},{18,2,2,2}};
static int MAP[4][NN],RV[8][NN]; static int TS[256][8]; static int RX[2]={0x4B,0xB3};
static inline u64 mx(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static inline int nodeof(M*m){ return (G(m,0x6203)>>1)|((G(m,0x6205)>>1)<<7)|((G(m,0x6215)&1)<<14); }
static int near_(int*D,int n){ int b=D[n]; if(b<1000000) return b; int l=n&(1<<14); for(int r=1;r<4;r++) for(int dx=-r;dx<=r;dx++) for(int dy=-r;dy<=r;dy++){ int x=(n&127)+dx,y=((n>>7)&127)+dy; if(x<0||x>127||y<0||y>127) continue; int k=D[x|y<<7|l]; if(k<b) b=k; k=D[x|y<<7]; if(k<b) b=k; } return b<1000000?b+8:b; }
static void maps(void){ for(int t=1;t<=3;t++){ char fn[99]; sprintf(fn,"work/map%d.bin",t); FILE*f=fopen(fn,"rb"); if(!f||fread(MAP[t],4,NN,f)!=NN){ printf("no %s\n",fn); exit(2);} fclose(f);} FILE*f=fopen("work/map4.bin","rb"); fread(RV,4,8*NN,f); fclose(f);
  static const int fy[4]={0x50,0x78,0xA0,0xC8}; int d[8][8]; for(int i=0;i<8;i++) for(int j=0;j<8;j++){ int n=(RX[i&1]>>1)|((fy[i>>1]>>1)<<7); d[i][j]=near_(RV[j],n); }
  // TS[S][i]: shortest tour from rivet i through all of S
  for(int S=0;S<256;S++) for(int i=0;i<8;i++){ if(!S){ TS[S][i]=0; continue; } int b=1<<28; for(int j=0;j<8;j++) if(S>>j&1){ int k=d[i][j]+TS[S&~(1<<j)][j]; if(k<b) b=k; } TS[S][i]=b; } }
// time left before the time-out on a girder screen (there the bonus only drops when a barrel is thrown); same estimate as in chain.c
static int dl(M*m){ int t6=G(m,0x6386); if(t6==3) return 0; if(t6==2) return G(m,0x6387)?G(m,0x6387):256; int r=300+G(m,0x62B1)*200; if(G(m,0x6393)&1) r+=G(m,0x638F)*24+G(m,0x62AF); else r+=(G(m,0x6392)&1)?90:100+(((G(m,0x601A)&31)+27)&31); return r; }
static int SD; static int late,HC=3; // level 22: also rank by the time left
static int score0(M*m,int par);
static int score(M*m,int par){ int h=score0(m,late&&G(m,0x6227)==1?(par-2000+dl(m))/HC:par); if(late&&G(m,0x6227)==1){ h=h*HC-dl(m)+2000; if(h<0) h=0; } return h; }
static int score0(M*m,int par){ if(G(m,0x6216)||G(m,0x621E)) return par; int n=nodeof(m),t=G(m,0x6227),h; if(t<4) h=near_(MAP[t],n); else { int S=0; for(int i=0;i<8;i++) if(G(m,0x6292+i)) S|=1<<i; h=1<<28; for(int j=0;j<8;j++) if(S>>j&1){ int k=near_(RV[j],n)+TS[S&~(1<<j)][j]; if(k<h) h=k; } if(!S) h=0; }
  if(h>=1000000) h=par+40; if(G(m,0x6217)==1) h+=300; return h; }
typedef struct{ int par; u8 act; } Lk; typedef struct{ M m; int h,par; u8 act; } Nd;
#define MAXL 2500
#define ROOTS 64
static M root[ROOTS]; static Mv rmv[ROOTS]; static int nr;
static Nd*C; static M*A,*B; static int*Ah,*Bh; static Lk*lk[MAXL]; static int NT; static long frames;
// one screen: beam width W, cap per position cell K. fills win[]/wmv[], returns number of completions
static int screen(int W,int K,u64 seed,M*win,Mv*wmv,int*depth){ int na=nr,nw=0,d; for(int i=0;i<nr;i++){ A[i]=root[i]; Ah[i]=score(&root[i],2000); } int first=0; static u8*cnt; if(!cnt) cnt=malloc(1<<22);
  int*ord=malloc(W*8*sizeof(int)); for(d=1;d<MAXL&&na;d++){ int nc=0; 
    #pragma omp parallel for num_threads(NT) schedule(dynamic,4)
    for(int i=0;i<na;i++){ M*s=&A[i]; int air=G(s,0x6216)==1||G(s,0x621E)>1,lad=G(s,0x6215),ham=G(s,0x6217)==1; for(int a=0;a<8;a++){ Nd*o=&C[i*8+a]; o->h=-1; if(air&&a) continue; if(lad&&(a==1||a==2||a>4)) continue; if(ham&&a>2) continue; o->m=*s; int st=0,f; for(f=0;f<STEP;f++){ o->m.in0=ACT[a][f]; o->m.in2=0; dk_frame(&o->m); int g=G(&o->m,0x600A); if(g==0x16){ st=1; break; } if(g!=0x0C||!G(&o->m,0x6200)){ st=2; break; } } if(st==2) continue; o->par=i; o->act=a; o->h= st? 0x70000000+f+1 : score(&o->m,Ah[i]); } }
    int L=na*8; int*key=malloc(L*sizeof(int)); int*id=malloc(L*sizeof(int)); int nk=0; for(int j=0;j<L;j++){ if(C[j].h<0) continue; if(C[j].h>=0x70000000){ if(nw<(late?ROOTS:8)){ int len=C[j].h-0x70000000; int x=C[j].par; static u8 ac[MAXL]; for(int e=d-1;e>=1;e--){ ac[e]=lk[e][x].act; x=lk[e][x].par; } Mv v={0}; v.cap=rmv[x].n+d*4+2000; v.b=malloc(v.cap*2); v.n=rmv[x].n; memcpy(v.b,rmv[x].b,2*v.n); for(int e=1;e<d;e++) for(int f=0;f<STEP;f++) mv_add(&v,ACT[ac[e]][f],0); for(int f=0;f<len;f++) mv_add(&v,ACT[C[j].act][f],0); wmv[nw]=v; win[nw++]=C[j].m; if(!first) first=d; } continue; }
      id[nk]=j; key[nk++]=C[j].h*(late?2:4)+(mx(seed*7919+d*65537ull+j)&31); }
    // counting sort by key (keys are small)
    { static int*bk; static int bn=1<<16; if(!bk) bk=malloc((bn+1)*sizeof(int)); memset(bk,0,(bn+1)*sizeof(int)); for(int i=0;i<nk;i++){ if(key[i]>=bn) key[i]=bn-1; bk[key[i]+1]++; } for(int i=0;i<bn;i++) bk[i+1]+=bk[i]; for(int i=0;i<nk;i++) ord[bk[key[i]]++]=id[i]; }
    memset(cnt,0,1<<22); lk[d]=malloc(W*sizeof(Lk)); int nb=0; for(int q=0;q<nk&&nb<W;q++){ Nd*o=&C[ord[q]]; M*m=&o->m; int riv=0; if(G(m,0x6227)==4) for(int i=0;i<8;i++) if(G(m,0x6292+i)) riv|=1<<i; u32 k=(G(m,0x6203)>>2)|((G(m,0x6205)>>2)<<6)|((G(m,0x6216)?1:0)<<12)|((G(m,0x6215)&1)<<13)|(riv<<14); if(cnt[k]>=K) continue; cnt[k]++; ord[nb+nk*0]=ord[q]; lk[d][nb++]=(Lk){o->par,o->act}; }
    #pragma omp parallel for num_threads(NT)
    for(int i=0;i<nb;i++){ B[i]=C[ord[i]].m; Bh[i]=C[ord[i]].h; }
    frames+=(long)na*20; free(key); free(id); M*T=A;A=B;B=T; int*t=Ah;Ah=Bh;Bh=t; na=nb; if(nw>=(late?ROOTS:8)||(first&&d>=first+(late?16:6))) break; }
  *depth=d; for(int e=1;e<=d&&e<MAXL;e++){ free(lk[e]); lk[e]=0; } free(ord); return nw; }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); maps(); if(getenv("SD")) SD=100000*atoi(getenv("SD")); const char*dir=v[1]; NT=atoi(v[2]); int coin=atoi(v[3]),maxs=atoi(v[4]),lv=c>5?atoi(v[5]):0,lp=c>6?atoi(v[6]):0; int WM=4000; A=malloc(WM*sizeof(M)); B=malloc(WM*sizeof(M)); Ah=malloc(WM*4); Bh=malloc(WM*4); C=malloc(WM*8L*sizeof(Nd));
  char fn[300]; int s0=0; for(int i=999;i>0;i--){ sprintf(fn,"%s/%03d.in",dir,i); FILE*f=fopen(fn,"rb"); if(f){ static u8 b[2]; dk_reset(&root[0],0x80); while(fread(b,1,2,f)==2) mv_fr(&root[0],&rmv[0],b[0],b[1]); fclose(f); s0=i; break; } }
  if(!s0) mv_start(&root[0],&rmv[0],coin,lv,lp); nr=1; sprintf(fn,"%s/log.txt",dir); FILE*lg=fopen(fn,"a"); setbuf(lg,0);
  for(int s=s0+1;s<=maxs;s++){ int L=G(&root[0],0x6229),ty=G(&root[0],0x6227); late=L>=22; if(getenv("HC")) HC=atoi(getenv("HC")); for(int i=0;i<nr;i++) ; time_t t0=time(0); int nw=0,d=0; static M win[ROOTS]; static Mv wmv[ROOTS]; memset(wmv,0,sizeof wmv); static const int WW[]={200,200,400,800,1600,1600},KK[]={2,3,3,4,4,6}; int tr; if(late&&ty==1) for(tr=0;tr<6&&!nw;tr++){ HC=(int[]){3,2,4,3,2,4}[tr]; nw=screen(tr<3?1600:WM,tr<3?6:10,s*100+tr+50+SD,win,wmv,&d); fprintf(lg,"   girder try HC %d: %d completions, layer %d\n",HC,nw,d); } if(!nw) frames=0; for(tr=0;tr<6&&!nw;tr++) nw=screen(WW[tr],KK[tr],s*100+tr+SD,win,wmv,&d);
    if(!nw){ fprintf(lg,"%03d level %d type %d FAILED after %ld s, last beam died at layer %d\n",s,L,ty,(long)(time(0)-t0),d); return 1; }
    int sf=rmv[0].n; // neutral stick through the scene between screens
    int k=0; for(int i=0;i<nw;i++){ M*m=&win[i]; int g=0; while((G(m,0x600A)!=0x0C||g<2)&&g<4000){ mv_fr(m,&wmv[i],0,0); g++; } if(g<4000){ if(k!=i){ win[k]=win[i]; wmv[k]=wmv[i]; } k++; } else free(wmv[i].b); } for(int i=0;i<nr;i++) free(rmv[i].b),rmv[i]=(Mv){0}; for(int i=0;i<k;i++){ root[i]=win[i]; rmv[i]=wmv[i]; } nr=k; if(!k){ fprintf(lg,"%03d no next screen\n",s); return 1; }
    sprintf(fn,"%s/%03d",dir,s); mv_save(&rmv[0],fn); fprintf(lg,"%03d level %d type %d done in %d play frames (try %d, %d completions), movie %d frames, lives %d, next %d-type %d, %ld s, %.0f k frames/s\n",s,L,ty,d*4,tr,nw,rmv[0].n,G(&root[0],0x6228),G(&root[0],0x6229),G(&root[0],0x6227),(long)(time(0)-t0),frames/1e3/(time(0)-t0+1));
    if(s==maxs) for(int i=0;i<nr;i++){ sprintf(fn,"%s/arrival_%02d",dir,i); mv_save(&rmv[i],fn); } } }
