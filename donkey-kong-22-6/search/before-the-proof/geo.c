// Small certificate for the bound.  The rivet mask is dropped from the state; every step is tried with all rivets
// present and with each single rivet missing.  One step only looks at tiles of one rivet at a time (the two probes
// are 7 or 8 pixels apart on one row, the columns are 104 apart), so this covers every mask: an over-approximation.
// The resulting state graph is explored completely (no time limit).  D[i][j] = least number of
// frames from ANY state just after a crossing event of rivet i to a crossing event of rivet j.
// Lower bound for all eight = min over orders of D[start][a]+D[a][b]+...  (Held-Karp over 256 masks x 8).
#include "dk.h"
#include "mk226.h"
#include "model.h"
#include "key.h"
static M base; static S*st; static u32 n,cap; static u32*idx; static u64 im;
static u32 find(const S*s,int add){ u64 i=key(s)&im; while(idx[i]){ if(!memcmp(&st[idx[i]-1],s,sizeof(S))) return idx[i]-1; i=(i+1)&im; } if(!add) return ~0u; if(n==cap){ cap*=2; st=realloc(st,cap*sizeof(S)); } if(n*1.3>im){ puts("full"); exit(3);} st[n]=*s; idx[i]=++n; return n-1; }
static const int ins[8]={0,I_R,I_L,I_U,I_D,I_J,I_J|I_R,I_J|I_L};
// step under mask variant v (0 = all present, 1..8 = rivet v-1 missing); returns the rivet removed or -1
static int step(S*s,int in,int v){ u8 m0=v?0xff&~(1<<(v-1)):0xff; s->mask=m0; mstep(s,in); int e=-1; if(s->mask!=m0) e=__builtin_ctz(m0&~s->mask); s->mask=0xff; canon(s); return e; }
#define EACH(i,x,e) for(int kk=(st[i].jmp||st[i].land)?1:8,jj=0;jj<kk;jj++) for(int vv=0;vv<9;vv++) for(int once=1;once;once=0) for(S x=st[i];once;once=0) for(int e=step(&x,ins[jj],vv);once;once=0)
int main(void){ rom_load(); mk_start(&base,22,5,0,0,0x80); for(int r=2;r<32;r++) for(int k=0;k<32;k++) TILE0[r][k]=base.vid[(31-k)*32+r];
  cap=1<<22; st=malloc(cap*sizeof(S)); im=(1<<25)-1; idx=calloc(im+1,4); S s=START; canon(&s); find(&s,1); u64 dead=0; u32 airn=0;
  for(u32 i=0;i<n;i++){ if(st[i].jmp||st[i].land) airn++; EACH(i,t,e){ if(!t.alive) dead++; else find(&t,1); } }
  printf("geometric states %u (airborne/landing %u, grounded/ladder %u), dying edges %lu\n",n,airn,n-airn,dead); fflush(stdout);
  int D[9][8]; u16*d=malloc(n*2); u32*q=malloc(n*4); // source 8 = start
  for(int src=0;src<9;src++){ memset(d,0xff,n*2); u32 h=0,t=0; for(int j=0;j<8;j++) D[src][j]=9999; if(src==8){ d[0]=0; q[t++]=0; } else for(u32 i=0;i<n;i++) EACH(i,x,e){ if(e==src&&x.alive){ u32 z=find(&x,0); if(d[z]==0xffff){ d[z]=0; q[t++]=z; } } }
    while(h<t){ u32 i=q[h++]; EACH(i,x,e){ if(e>=0&&d[i]+1<D[src][e]) D[src][e]=d[i]+1; if(x.alive){ u32 z=find(&x,0); if(d[z]==0xffff){ d[z]=d[i]+1; q[t++]=z; } } } } }
  puts("D (rows: from rivet 0..7, start; columns: to rivet 0..7; rivet = 2*row+side, row 0 top)"); for(int i=0;i<9;i++){ for(int j=0;j<8;j++) printf(" %4d",D[i][j]); puts(""); }
  static int H[256][8]; for(int m=0;m<256;m++) for(int j=0;j<8;j++) H[m][j]=99999; for(int j=0;j<8;j++) H[1<<j][j]=D[8][j]; int bk[9]; for(int i=0;i<9;i++) bk[i]=99999;
  for(int m=1;m<256;m++) for(int j=0;j<8;j++) if(H[m][j]<99999){ int c=__builtin_popcount(m); if(H[m][j]<bk[c]) bk[c]=H[m][j]; for(int k=0;k<8;k++) if(!((m>>k)&1)){ int v=H[m][j]+D[j][k]; if(v<H[m|1<<k][k]) H[m|1<<k][k]=v; } }
  printf("lower bound for k rivets:"); for(int i=1;i<9;i++) printf(" %d:%d",i,bk[i]); puts("");
  // longest airborne stretch (frames with jmp!=0) from any state, for the time-out grace
  // airborne time with a fixed mask: from every non-airborne state, all 8 inputs, all 256 masks
  int best=0,bestland=0; u64 sims=0; for(u32 i=0;i<n;i++) if(!st[i].jmp) for(int m=0;m<256;m++) for(int j=0;j<8;j++){ S x=st[i]; x.mask=m; mstep(&x,ins[j]); int c=0; while(x.alive&&x.jmp){ c++; mstep(&x,0); if(c>5000){ puts("endless flight"); return 5; } } sims++; if(c>best) best=c; if(x.alive&&c>bestland) bestland=c; }
  printf("frames that end airborne in one flight, any mask (%lu flights): at most %d, survived flights at most %d\n",sims,best,bestland);
  printf("last play frame on which the screen could end at level 22: 1105 + %d + 1 = %d ; bound for eight rivets %d\n",best,1106+best,bk[8]); }
