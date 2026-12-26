// trip IN OUT SLOT WIDTH THREADS SEED LAYERS : sends one of the two standing fires (SLOT 1 or 3) on a round trip that pauses its turn counter (+16h) by exactly WANT (7) steps modulo 43:
// up the ladder at x 62 (freezing at its top), right along the second floor, up the ladder at x 73, down again, left past x 62, right, down the ladder at x 62, standing again on the same spot.
// With SETTLE=1 any pause will do and the fire only has to end standing at x 62 on the bottom floor.
// The other fire keeps standing, Jumpman lives, no barrel goes. Inputs only. Layers of 32 frames that start right after the asking frames.
#ifndef FIXED // -DFIXED: the fixed-wait model (DMA wait always 8n+4 cycles, no sound processor)
#define WITH_SND
#endif
#include <omp.h>
#include <time.h>
#include "dk.h"
#include "movie.h"
#define PL 32
static inline u64 mx(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static int still(M*m,int b){ return (G(m,b)&1)&&((G(m,b+0x19)==2&&G(m,b+0x0D)==0)||G(m,b+0x1C)); }
static int bcd(M*m){ int a=0; for(int i=2;i>=0;i--){ int b=G(m,0x60B2+i); a=a*100+(b>>4)*10+(b&15); } return a; }
static int N100=-1; // env N100: exactly so many awards of 100 (jumps over the one standing fire) before the travelling fire comes home; -1 = any
static int ANYEND=0; // 1: the end cells of the fire need not be the same as at the start (only for the way to the start of a lap)
static int SL,OT,TM; static u8 R0[32]; // the fire's cells at the start
typedef struct { M m; int h,par,pa,ph; int c1,c3,co,last; u8 ref,p13; u8 a[PL]; u8 n; } Nd; typedef struct { int par; u8 a[PL]; } Lk; // pa = pause so far, ph = part of the trip
static int bad(M*m){ return G(m,0x600A)!=0x0C||!G(m,0x6200)||G(m,0x62B1)<TM||!still(m,OT); }
static int same(M*m,int why){ int k=0; for(int i=0;i<32;i++){ if(i==0x16||i==0x13||i==0x05||i==0x03) continue; if(G(m,SL+i)!=R0[i]){ k++; if(why) printf(" +%02x %02x/%02x",i,G(m,SL+i),R0[i]); } } return k; }
// walking picture: every pixel walked or climbed down moves it one step in a cycle of six. On the way home the number of steps left is known (to x 63, 35 down, 1 left), so a wrong end can be seen early
static int pic(u8 look,u8 an){ return ((look&3)==2?3:0)+2-an; }
static int homeok(M*m){ int x=G(m,SL+0xE),y=G(m,SL+0xF),left=(G(m,SL+0xD)==4?0:0x63-x)+(G(m,SL+0xD)==4?0xF0 - y:35)+1; return (pic(G(m,SL+7),G(m,SL+0x15))+left)%6==pic(R0[7],R0[0x15]); }
static void phase(Nd*o){ M*m=&o->m; int x=G(m,SL+0xE),y=G(m,SL+0xF),d=G(m,SL+0xD),f=G(m,SL+0x1C),up=d==8,dn=d==4; int fl= y>0xE0?1:y>0xC4?2:y>0xA0?3:9;
  switch(o->ph){ case 0: if(up) o->ph=1; break; case 1: if(!up&&!f&&fl==2&&G(m,SL+0x19)!=2&&!G(m,SL+0x1D)) o->ph=2; break; case 2: if(up) o->ph=abs(x-0x73)<4?3:90; else if(dn) o->ph=90; else if(G(m,SL+0x19)==2) o->ph=90; break;
   case 3: if(G(m,SL+0x19)==2) o->ph=90; else if(!up) o->ph=4; break; case 4: if(dn) o->ph=abs(x-0x73)<4?5:90; else if(up||G(m,SL+0x19)==2) o->ph=90; break; case 5: if(!dn) o->ph=6; break;
   case 6: if(G(m,SL+0x19)==2&&!dn&&x>0x63) o->ph=90; else if(dn) o->ph=abs(x-0x63)<4?7:90; else if(up) o->ph=90; break; case 7: if(!dn) o->ph=8; break; case 8: if(x<0x62||x>0x63||f||up) o->ph=90; break; } // a fire that does not stop right under the ladder is lost
  }
static int val(Nd*o){ M*m=&o->m; int x=G(m,SL+0xE),y=G(m,SL+0xF),d=G(m,SL+0xD),v=0; switch(o->ph){ case 0: v=0; break; case 1: v=(0xF0 - y)+(G(m,SL+0x1C)?(256-G(m,SL+0x1C))/3:0); break; case 2: v=200-abs(x-0x72)+(d==1&&x<0x73?20:0); if(x>0x74) v-=40; break; case 3: v=(0xCE - y)*4; break;
   case 4: v=200-abs(x-0x72)+(d==1&&x<0x73?20:0); if(x>0x74) v-=40; break; case 5: v=(y-0xB0)*4; break; case 6: v= x>0x62? 100-(x-0x62)+(d!=1?10:0):130+(d==1?20:0)-(0x62-x)/2; if(x<=0x62&&G(m,SL+0x19)==2) v+=30; break; case 7: v=(y-0xCF)*4+(G(m,SL+0x19)==2?300:0); break; case 8: v=still(m,SL)?300-20*same(m,0):0; break; default: return -5000; }
  // stand mode can only start when the frame counter is 1: that has to happen between the foot of the ladder at x 73 and the foot of the ladder at x 62
  if(G(m,SL+0x19)!=2&&o->ph>=2&&o->ph<=7){ int ev=(G(m,0x601A)-1)&255,t5=o->ph==2?(x<0x73?(0x73-x)*3/2:40)+120:o->ph==3?(y-0xB6)*7/2+35:o->ph==4?40:0,len=o->ph==7?(0xF0-y)*9/8:o->ph==6?(0xF0-0xCD)*9/8+40:110,w=(ev-t5)&255; if(w>len) v-=o->ph>=5?550:250; }
  int jx=G(m,0x6203); if(N100<0) return o->ph*600+v-(jx<0x6B||jx>0x90?60:0);
  int dx=abs(jx-0x62),w=0; if(o->c1<N100){ if(o->ph==6) v=G(m,SL+0x19)==2?-300:60; w=dx>=10&&dx<=26?120:dx<10?40:120-3*(dx-26); if(w<-200) w=-200; } else w=jx>=0x6B&&jx<=0x90?60:0; return o->ph*600+v+w+260*o->c1; }
static inline int fr(Nd*o,int in){ M*m=&o->m; m->in0=in; m->in2=0; dk_frame(m); o->a[o->n++]=in; int e=G(m,SL+0x13)!=o->p13; o->p13=G(m,SL+0x13); if(e) o->ref=(o->ref+42)%43; { int s=bcd(m),z=(s-o->last+1000000)%1000000; if(z){ o->last=s; if(z==100) o->c1++; else if(z==300) o->c3++; else o->co++; } } { int p0=o->ph; phase(o); if(!ANYEND&&((o->ph==6&&G(m,SL+0x19)==2&&G(m,SL+0xE)<=0x63)||o->ph==7)&&!homeok(m)) o->ph=90; if(!ANYEND&&o->ph==8&&still(m,SL)&&same(m,0)) o->ph=90; if(N100>=0&&(o->c1>N100||(p0==6&&o->ph==7&&o->c1<N100))) o->ph=90; } o->pa=(G(m,SL+0x16)-o->ref+86)%43; if(o->ph==7&&G(m,SL+0x19)!=2&&((G(m,0x601A)-1)&255)>(0xF2-G(m,SL+0xF))*5/4+3) o->ph=90; return !bad(m)&&o->ph<50; }
static int lay(Nd*S,u64 q,Nd*res){ static const u8 DI[8]={1,2,0,1,2,0,4,8},GI[8]={0,1,2,4,8,0,1,2}; int it=DI[(q>>3)&7],spent=0,jp=(q>>9)%5<2?(int)((q>>17)%26):99,aw=1+((q>>25)&1); Nd o=S[0]; q=mx(q);
  while(o.n<PL){ q=mx(q+0x9e3779b97f4a7c15ull); int air=G(&o.m,0x6216)||G(&o.m,0x621E),in=air?aw:(q&3)?it:GI[(q>>4)&7]; if(!air&&o.n==jp){ int j=it&3; if(N100>=0&&(q>>45)%3) j=G(&o.m,0x6203)<0x62?1:2; in=16|j; aw=j?j:aw; } if(++spent>300) return 0; if(fr(&o,in)){ S[o.n]=o; continue; }
    int k=o.n-1-(int)((q>>10)%7); if(k<0) k=0; while(k>0&&(G(&S[k].m,0x6216)||G(&S[k].m,0x621E))) k--; o=S[k]; if((q>>20)%3==0) it=DI[(q>>23)&7]; if((q>>30)%4==0) jp=99; }
  *res=o; return 1; }
static int cmpd(const void*x,const void*y){ u64 a,b; memcpy(&a,x,8); memcpy(&b,y,8); return a<b?1:a>b?-1:0; }
int main(int c,char**v){ setbuf(stdout,0); rom_load(); if(getenv("ANYEND")) ANYEND=1; if(getenv("N100")) N100=atoi(getenv("N100")); int SETTLE=getenv("SETTLE")!=0,s=atoi(v[3]),W=atoi(v[4]),NT=atoi(v[5]),LL=atoi(v[7]),WANT=getenv("WANT")?atoi(getenv("WANT")):7; u64 seed=atoi(v[6]); SL=0x6400+32*s; OT=0x6400+32*(4-s); static M r; Mv mv={0}; dk_reset(&r,0x80); { FILE*f=fopen(v[1],"rb"); u8 b[2]; if(!f) return 2; while(fread(b,1,2,f)==2) mv_fr(&r,&mv,b[0],b[1]); fclose(f); } TM=G(&r,0x62B1);
  if(bad(&r)||!still(&r,SL)){ puts("start not usable"); return 1; }
  { static const u8 GI[8]={0,1,2,4,8,0,1,2}; u64 q=mx(seed); static M t; int ok=0,n=0; static u8 a[99]; for(int k=0;k<200000&&!ok;k++){ t=r; n=0; ok=1; while((G(&t,0x601A)&31)||G(&t,0x6216)){ q=mx(q+1); a[n]=GI[q&7]; t.in0=a[n++]; t.in2=0; dk_frame(&t); if(bad(&t)||!still(&t,SL)||n>90){ ok=0; break; } } } if(!ok){ puts("cannot align"); return 1; } for(int i=0;i<n;i++) mv_add(&mv,a[i],0); r=t; }
  memcpy(R0,&G(&r,SL),32); printf("start frame %d D%d J %02x fire %d at %02x,%02x turn %d, other standing %d\n",mv.n,G(&r,0x6380),G(&r,0x6203),s+1,G(&r,SL+0xE),G(&r,SL+0xF),G(&r,SL+0x16),still(&r,OT));
  int MC=W*8; Nd*A=malloc((long)W*sizeof(Nd)),*C=malloc((long)(MC+NT)*sizeof(Nd)); Lk*lk=malloc((LL+1L)*W*sizeof(Lk)); u64*sk=malloc(MC*8L+99); memset(&A[0],0,sizeof(Nd)); A[0].m=r; A[0].ref=G(&r,SL+0x16); A[0].p13=G(&r,SL+0x13); A[0].last=bcd(&r); int na=1,d,hit=-1; time_t t0=time(0);
  for(d=0;d<LL&&hit<0;d++){ int nx=0; long tr=(long)W*60;
    #pragma omp parallel num_threads(NT)
    { Nd*S=malloc((PL+2)*sizeof(Nd)),*res=malloc(sizeof(Nd));
      #pragma omp for schedule(dynamic,4)
      for(long j=0;j<tr;j++){ int fu;
        #pragma omp atomic read
        fu=nx; if(fu>=MC) continue; int i=j%na; S[0]=A[i]; S[0].n=0; if(!lay(S,mx(seed*1000003+d*65537ull+j*0x9e3779b97f4a7c15ull),res)) continue; res->par=i; res->h=val(res)*8+(int)(mx(j*77+d)%300); int z;
        #pragma omp atomic capture
        z=nx++; if(z<MC) C[z]=*res; }
      free(S); free(res); }
    if(nx>MC) nx=MC; if(!nx){ printf("stuck at layer %d\n",d); break; } for(int i=0;i<nx;i++) sk[i]=((u64)(u32)(C[i].h+(1<<30))<<32)|i; qsort(sk,nx,8,cmpd); static int pc[100000]; memset(pc,0,W*4); static int cell[65536]; memset(cell,0,sizeof cell); int nb=0;
    for(int z=0;z<nx&&nb<W;z++){ Nd*o=&C[sk[z]&0xffffffff]; if(pc[o->par]>=4&&na>8) continue; u32 ce=mx(G(&o->m,SL+0xE)|G(&o->m,SL+0xF)<<8|(u64)G(&o->m,SL+0xD)<<16|(u64)(G(&o->m,0x6203)>>3)<<24|(u64)o->ph<<32|(u64)(G(&o->m,SL+0x1C)>>3)<<40|(u64)(G(&o->m,SL+0x19)&3)<<45|(u64)o->pa<<47|(u64)(o->c1&31)<<53|(u64)(o->ph==6?pic(G(&o->m,SL+7),G(&o->m,SL+0x15)):0)<<58)&65535; if(cell[ce]>=4) continue; cell[ce]++; pc[o->par]++; Lk*l=&lk[(d+1)*W+nb]; l->par=o->par; memcpy(l->a,o->a,PL); A[nb++]=*o; } na=nb;
    if(d%8==7){ Nd*o=&A[0]; M*m=&o->m; printf("layer %d (%ld s) pool %d best: part %d fire %02x,%02x dir %d freezer %d frozen %d pause %d J %02x,%02x hundreds %d\n",d,(long)(time(0)-t0),na,o->ph,G(m,SL+0xE),G(m,SL+0xF),G(m,SL+0xD),G(m,SL+0x19),G(m,SL+0x1C),o->pa,G(m,0x6203),G(m,0x6205),o->c1); }
    for(int i=0;i<na;i++) if(A[i].ph==8&&still(&A[i].m,SL)&&(N100<0||A[i].c1==N100)){ static int pr; if(pr<20){ pr++; printf("  back and standing, pause %d, cells that differ:",A[i].pa); same(&A[i].m,1); puts(""); } if((SETTLE?G(&A[i].m,SL+0xE)==0x62&&G(&A[i].m,SL+0xF)==0xF0:A[i].pa==WANT&&!same(&A[i].m,0))&&!G(&A[i].m,0x6216)){ hit=i; break; } } }
  int x=hit>=0?hit:0; static int ch[5000]; for(int e=d;e>=1;e--){ ch[e]=x; x=lk[e*W+x].par; } for(int e=1;e<=d;e++) for(int f=0;f<PL;f++) mv_add(&mv,lk[e*W+ch[e]].a[f],0); mv_save(&mv,v[2]); printf("awards 100: %d, 300: %d, other %d\n",A[hit>=0?hit:0].c1,A[hit>=0?hit:0].c3,A[hit>=0?hit:0].co); printf(hit>=0?"DONE: frame %d saved\n":"not done, best saved: frame %d\n",mv.n); return hit<0; }
