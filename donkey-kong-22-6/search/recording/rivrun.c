// Makes varied test runs on a set-up level-22 rivet screen for the comparison with MAME: searches (with the real enemies) for
// inputs that take a hammer, smash, remove rivets and let the bonus run out; three lives. rivrun SEED NAME -> work/NAME.in/.poke
#ifndef FIXED // -DFIXED: fixed-wait model, no sound processor
#define WITH_SND
#endif
#include <omp.h>
#include "dk.h"
#define G(q,a) ((q)->ram[(a)-0x6000])
static u8 in[400000]; static int n; static M m; static u64 rs; static u32 rnd(void){ rs=rs*6364136223846793005ull+1442695040888963407ull; return rs>>33; }
static void fr(int a,int b){ m.in0=a; m.in2=b; in[2*n]=a; in[2*n+1]=b; n++; dk_frame(&m); }
#define ST 4
static const u8 ACT[][ST]={{0,0,0,0},{1,1,1,1},{2,2,2,2},{4,4,4,4},{8,8,8,8},{16,0,0,0},{17,1,1,1},{18,2,2,2}};
#define CAP 24000
static M*A,*B; typedef struct{int p; u8 a;} L; static L*lk[600];
// goal 1: hammer in hand; 2: rivets left <= arg; 3: still alive when the time-out state reaches 2; 4: something smashed (6350)
static int goal(M*q,int g,int arg){ return g==1?G(q,0x6217)==1:g==2?G(q,0x6290)<=arg:g==3?G(q,0x6386)>=2:G(q,0x6350)!=0; }
static int seek(int g,int arg,int maxd,int K){ int na=1; A[0]=m; int hit=-1,d; static u8 cnt[1<<18];
  for(d=1;d<maxd&&hit<0&&na;d++){ lk[d]=malloc(CAP*sizeof(L)); int nb=0; memset(cnt,0,sizeof cnt); u32 off=rnd(); int*o=malloc(na*sizeof(int)); for(int i=0;i<na;i++) o[i]=i; for(int i=na-1;i>0;i--){ int j=rnd()%(i+1),t=o[i];o[i]=o[j];o[j]=t; }
    #pragma omp parallel for num_threads(6) schedule(dynamic,8)
    for(int oi=0;oi<na;oi++){ int i=o[oi]; M*s=&A[i]; int air=G(s,0x6216)==1||G(s,0x621E)>1,lad=G(s,0x6215),ham=G(s,0x6217)==1; for(int a=0;a<8&&hit<0;a++){ if(air&&a) break; if(lad&&(a==1||a==2||a>4)) continue; if(ham&&a>2) continue; M t=*s; int ok=1,h=0; for(int f=0;f<ST;f++){ t.in0=ACT[a][f]; t.in2=0; dk_frame(&t); if(G(&t,0x600A)!=0x0C||!G(&t,0x6200)) { ok=0; break; } if(goal(&t,g,arg)) h=1; } if(!ok) continue;
        u32 k=(G(&t,0x6203)>>1)|((G(&t,0x6205)>>2)<<7)|(air<<13)|((lad&1)<<14)|((G(&t,0x6290)&7)<<15);
        #pragma omp critical
        { if(h&&hit<0){ hit=nb<CAP?nb:CAP-1; B[hit]=t; lk[d][hit]=(L){i,a}; nb=hit+1; } else if(hit<0&&cnt[k]<K&&nb<CAP){ cnt[k]++; B[nb]=t; lk[d][nb++]=(L){i,a}; } } } }
    free(o); M*T=A;A=B;B=T; na=nb; }
  d--; int r=hit>=0; if(hit<0&&na>0) hit=rnd()%na; if(hit>=0){ static u8 ac[600]; int x=hit; for(int e=d;e>=1;e--){ ac[e]=lk[e][x].a; x=lk[e][x].p; } for(int e=1;e<=d;e++) for(int f=0;f<ST;f++) fr(ACT[ac[e]][f],0); }
  for(int e=1;e<=d;e++) free(lk[e]); return r; }
int main(int c,char**v){ rom_load(); A=malloc(CAP*sizeof(M)); B=malloc(CAP*sizeof(M)); rs=atoi(v[1])*12345677ull+5; dk_reset(&m,0x80); int coin=600+rnd()%200; while(n<coin) fr(0,0); for(int i=0;i<6;i++) fr(0,0x80); for(int i=0;i<30;i++) fr(0,0); for(int i=0;i<6;i++) fr(0,4); while(!(G(&m,0x6005)==3&&G(&m,0x600A)==8)) fr(0,0);
  char fn[200]; sprintf(fn,"work/%s.poke",v[2]); FILE*f=fopen(fn,"w"); int pk[4][2]={{0x6229,22},{0x622A,0x78},{0x622B,0x3A},{0x6227,4}}; for(int i=0;i<4;i++){ G(&m,pk[i][0])=pk[i][1]; fprintf(f,"%d %d %d\n",n,pk[i][0],pk[i][1]); } fclose(f);
  for(int life=0;life<3;life++){ while(G(&m,0x600A)!=0x0C) fr(0,0); int s0=n; printf("life %d from frame %d:",life+1,n);
    if(life<2){ if(seek(1,0,250,4)){ printf(" hammer at %d;",n-s0); int k=seek(4,0,130,3); printf(" smash %d at %d;",k,n-s0); } }
    for(int r=7;r>=(life==2?1:4)&&G(&m,0x600A)==0x0C;r--) if(G(&m,0x6290)>r){ int q=seek(2,r,170,3); printf(" rivets left %d at %d;",G(&m,0x6290),n-s0); if(!q) break; }
    if(G(&m,0x600A)==0x0C) printf(" time-out alive %d at %d;",seek(3,0,300,2),n-s0); int l=0; while(G(&m,0x600A)==0x0C&&l<700){ fr(0,0); l++; } printf(" play ends at %d\n",n-s0); while(G(&m,0x600A)==0x0D&&l<3000){ fr(0,0); l++; } }
  for(int i=0;i<900;i++) fr(0,0); sprintf(fn,"work/%s.in",v[2]); f=fopen(fn,"wb"); fwrite(in,2,n,f); fclose(f); printf("%s: %d frames\n",v[2],n); }
