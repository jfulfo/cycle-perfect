// A player that looks ahead with random rollouts in the exact model.
#include "model2.h"
static u32 brs=12345; static inline u32 brnd(void){ brs^=brs<<13; brs^=brs>>17; brs^=brs<<5; return brs; }
static const u8 BJ[4]={J_R,J_D,J_L,J_U};
typedef struct { double dot,en,ghost,fruit,clear,die; int H,R; } W; // rewards
static inline int bopen(G*g,int l,int h){ return (tl(g,l,h)&0xC0)!=0xC0; }
// rollout policy: at tile centres go on, turn at random, look for dots along the lines
static int bpolicy(G*g,int d,int greedy){ if((g->d[8]&7)!=4||(g->d[9]&7)!=4) return d; int l=g->d[0x39],h=g->d[0x3a]; if(h<0x22||h>0x39) return d; if((int)(brnd()&15)<greedy){ int b=99,bk=-1,o=brnd()&3; for(int i=0;i<4;i++){ int k=i^o,l2=l,h2=h; for(int t=1;t<b&&t<9;t++){ l2+=VL[k]; h2+=VH[k]; if(h2<0x21||h2>0x3a) break; u8 c=tl(g,l2,h2); if((c&0xC0)==0xC0) break; if(c==0x10||c==0x14){ b=t; bk=k; break; } } } if(bk>=0) return BJ[bk]; }
  int cur=d==J_R?0:d==J_D?1:d==J_L?2:3; for(int i=0;i<6;i++){ int k=brnd()&3; if(k==(cur^2)&&(brnd()&7)) continue; if(bopen(g,l+VL[k],h+VH[k])) return BJ[k]; } return d; }
static int edl(G*g,int*L,int*H){ int l=g->d[0x39],h=g->d[0x3a]; static u8 v[64][64]; static int q[2048]; memset(v,0,sizeof v); int a=0,b=0; v[l&63][h&63]=1; q[b++]=l<<8|h; while(a<b){ int c=q[a++]; l=c>>8; h=c&255; u8 t=tl(g,l,h); if(t==0x10||t==0x14||(t!=0x40&&0)){ *L=l; *H=h; return 1; } for(int k=0;k<4;k++){ int l2=l+VL[k],h2=h+VH[k]; if(h2<0x21||h2>0x3a||l2<0x20||l2>0x3f||v[l2&63][h2&63]||!bopen(g,l2,h2)) continue; v[l2&63][h2&63]=1; q[b++]=l2<<8|h2; } } return 0; }
static u8 bmap[64][64]; static void bmapto(G*g,int l,int h){ static int q[2048]; memset(bmap,255,sizeof bmap); int a=0,b=0; bmap[l&63][h&63]=0; q[b++]=l<<8|h; while(a<b){ int c=q[a++]; l=c>>8; h=c&255; for(int k=0;k<4;k++){ int l2=l+VL[k],h2=h+VH[k]; if(h2<0x21||h2>0x3a||l2<0x20||l2>0x3f||bmap[l2&63][h2&63]!=255||!bopen(g,l2,h2)) continue; bmap[l2&63][h2&63]=bmap[l][h]+1; q[b++]=l2<<8|h2; } } }
static int bot(G*g,int d,W*w,double*val){ int L,H,have=edl(g,&L,&H); if(have) bmapto(g,L,H); double best=-1e18; int bd=d; int l0=g->d[0x39],h0=g->d[0x3a];
  for(int k=0;k<4;k++){ if(h0>=0x21&&h0<=0x3a&&!bopen(g,l0+VL[k],h0+VH[k])) continue; double s=0; for(int r=0;r<w->R;r++){ G x=*g; int dd=BJ[k],gr=brnd()&15,f; EV ev; double v=0; for(f=0;f<w->H;f++){ if(f>5) dd=bpolicy(&x,dd,gr); int e=gframe(&x,dd,&ev); if(ev.eat) v+=w->ghost*(1<<ev.eat); if(ev.fruit) v+=w->fruit; if(ev.dot){ v+=w->dot*(1-f*0.5/w->H); if(ev.en) v-=w->en+w->dot; if(x.e[0x0e]==0xf4){ v+=w->clear; break; } } if(e){ v-=w->die*(1-0.7*f/w->H); break; } }
      if(have){ int m=bmap[x.d[0x39]&63][x.d[0x3a]&63]; if(m<255) v-=m*w->dot*0.15; } s+=v; } s/=w->R; if(s>best){ best=s; bd=BJ[k]; } } if(val) *val=best; return bd; }
