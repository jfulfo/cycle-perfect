/* Independent measurement of the written Dragster rules (no Lean involved). MIT-style rules from
   docs/FINDINGS.md of c0ntracode/dragster-breakdown, re-implemented from the text. */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#define NS (32*5*2*2*256)
static const int MASK[5]={0,0,2,6,14}, INC[5]={3,1,1,1,1};
static int limit(int r,int g){ if(g==1) return r; int c=r>=20, a=r; for(int i=1;i<g;i++){ a=2*a+c; c=a>>8; a&=255;} return a; }
static int enc(int r,int g,int c,int p,int v){ return ((((r*5+g)*2+c)*2+p)<<8)|v; }
static int allow_early;
/* returns successor key, -1 blown, -2 early */
static int step(int s,int fire,int left,int fr,int cnt){
  int v=s&255,q=s>>8,p=q&1,c=(q>>1)&1; q>>=2; int g=q%5,r=q/5,y=c?0:g;
  if((fr&MASK[y])==0){ r=fire?r+INC[y]:(r>=INC[y]?r-INC[y]:0); if(r>=32) return -1; }
  if(y){ int t=limit(r,y); if(t>v){ if(t-v>=16) r--; v+=2; } else if(t<v) v--; }
  if(r<0||v>255) abort();
  if(left&&!p) c=1; else if(p&&!left){ if(cnt&&!allow_early) return -2; if(g<4) g++; c=0; }
  return enc(r,g,c,left,v);
}
static int A[NS],B[NS];
/* N = timed steps allowed; prune = drop states that cannot finish by timed step N */
static int run(int c0,int ph,int N,int prune,long*tot,int*mx,int*best){
  int first=(c0+1)/2,last=first+N-1; int*cur=A,*nxt=B; memset(cur,-1,sizeof A); cur[0]=0; *tot=0;*mx=0;*best=0;
  for(int k=0;k<=last;k++){ int fr=(ph+2*k)&255,cnt=c0>2*k?c0-2*k:0,sz=0,fin=0; memset(nxt,-1,sizeof A);
    for(int s=0;s<NS;s++){ int d=cur[s]; if(d<0) continue; sz++; int v=s&255,d2=d+v; if(d2>*best)*best=d2;
      if(v&&(d2>>8)>0x60){ fin=1; continue; }
      for(int m=0;m<4;m++){ int t=step(s,m&1,m>>1,fr,cnt); if(t<0) continue;
        if(prune){ int b=d2,w=t&255; for(int j=k+1;j<=last;j++){ b+=w; w=w+2<255?w+2:255; } if((b>>8)<=0x60) continue; }
        if(d2>nxt[t]) nxt[t]=d2; } }
    *tot+=sz; if(sz>*mx)*mx=sz; if(fin) return k-first+1; int*x=cur;cur=nxt;nxt=x; }
  return -1; }
int main(){ long tot,sum; int mx,best,gmx;
  for(int c=157;c<=158;c++) for(int p=0;p<16;p+=2){ int r=run(c,p,200,0,&tot,&mx,&best); printf("cnt0=%d phase=%2d first legal finish: %d timed steps\n",c,p,r); }
  for(int pr=0;pr<2;pr++){ sum=0;gmx=0; int anyfin=0,gb=0; for(int c=157;c<=158;c++) for(int p=0;p<16;p+=2){ int r=run(c,p,166,pr,&tot,&mx,&best); sum+=tot; if(mx>gmx)gmx=mx; if(r>=0)anyfin=1; if(best>gb)gb=best; if(!pr&&c==157) printf("  phase %d margin after 166: %d\n",p,best-24832);}
    printf("prune=%d: finish within 166: %d, entries %ld, max layer %d, best distance %d (short by %d)\n",pr,anyfin,sum,gmx,gb,24832-gb); }
  allow_early=1; int b=999; for(int c=157;c<=158;c++) for(int p=0;p<16;p+=2){ int r=run(c,p,200,0,&tot,&mx,&best); printf("false start allowed: cnt0=%d phase=%2d: %d timed steps\n",c,p,r); if(r<b)b=r; }
  printf("false start best: %d timed steps = %d.%02d\n",b,b*334/10000,b*334/100%100); }
