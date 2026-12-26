// Which cells take values outside the start table of the theorem at real starts of 22-6?   startcheck TABLES N [movies.mov ...]
// Starts: random play of the earlier screens of level 22 (ended by the game's own completion mode 16, set here after a random time), restarts
// after a death on 22-6, one and two players, all switch settings, bonus life given or not; and starts inside movies.
#include "dk.h"
#include "mk226.h"
#include "iface.h"
#define R(a) (m->ram[(a)-0x6000])
static u64 rs=0x9E3779B97F4A7C15ull; static u32 rn(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs>>16; }
static int mn[0x1801],mx[0x1801]; static u64 cnt[0x1801],nst,nbad,kind[8]; static int smn[0x1801],smx[0x1801];
static void at(M*m,int k){ Tab*t=tab_need(R(0x622D)?"MC":"MA"); int b=0; nst++; kind[k]++; for(int a=0x6000;a<0x7800;a++) if(t->has[a-0x6000]){ int x=cellval(m,a),i=a-0x6000; if(x<smn[i]) smn[i]=x; if(x>smx[i]) smx[i]=x; if(!fits(t,a,x)){ b=1; if(!cnt[i]++) mn[i]=mx[i]=x; if(x<mn[i]) mn[i]=x; if(x>mx[i]) mx[i]=x; } } nbad+=b; if(m->z.sp.w!=0x6C00) puts("stack pointer");
  /* START_OUT: file for the recorded states, read by lean/StartMain.lean (4113 bytes each) */
  static FILE*o; static int once; if(!once++) o=getenv("START_OUT")?fopen(getenv("START_OUT"),"wb"):0;
  if(o){ fwrite(m->ram,1,0xC00,o); fwrite(m->vid,1,0x400,o); u8 q[17]={m->nmi_mask,m->z.af.b.h,m->z.af.b.l,m->z.bc.b.h,m->z.bc.b.l,m->z.de.b.h,m->z.de.b.l,m->z.hl.b.h,m->z.hl.b.l,m->z.ix.b.h,m->z.ix.b.l,m->z.iy.b.h,m->z.iy.b.l,m->z.sp.b.h,m->z.sp.b.l,m->z.pc.b.h,m->z.pc.b.l}; fwrite(q,1,17,o); fflush(o); } }
static int is226(M*m){ return R(0x600A)==0x0C&&R(0x6227)==4&&R(0x6229)==22; }
/* one vblank; notes the first pass of 02BD in play mode */ static int on,pend,first; static u64 late; static M last; static void fr(M*m,int k){ while(m->cyc<FRAME_CYC){ if(m->nmi_pend){ m->nmi_pend=0; m->cyc+=z80_nmi(m); } if(m->z.pc.w==0x02BD){ int n=is226(m); if(n&&!on){ pend=1; first=0; } if(!n) pend=0; if(n&&pend){ last=*m; if(!first++){ Tab*t=tab_need(R(0x622D)?"MC":"MA"); if(fits_all(t,m,0)) late++; } } on=n; } if(m->z.pc.w==0x1AC3&&pend){ pend=0; at(&last,k); } m->cyc+=z80_step(m); } m->cyc-=FRAME_CYC; m->frame++; if(m->nmi_mask) m->nmi_pend=1; else m->lag++; }
int main(int c,char**v){ setvbuf(stdout,0,_IOLBF,0); rom_load(); iface_load(v[1]); int N=atoi(v[2]); static M mm; M*m=&mm; for(int i=0;i<0x1801;i++) smn[i]=999,smx[i]=-1;
  for(int q=3;q<c;q++){ static u8 b[400000]; FILE*f=fopen(v[q],"rb"); if(!f) continue; int n=fread(b,1,sizeof b,f); fclose(f); u32*h=(u32*)b; if((int)h[3]!=n-16) continue; on=0; mk_start(m,h[0],h[1],h[2],0,0x80); for(u32 i=0;i<h[3];i++){ m->in0=b[16+i]; fr(m,0); } }
  printf("starts in movies: %lu\n",nst);
  for(int g=0;g<N;g++){ on=0; int two=rn()%3==0, dsw=rn()&0x7F; if(rn()&1) dsw=0; dsw|=0x80; dk_reset(m,dsw); int w=300+rn()%700; for(int i=0;i<w;i++){ m->in0=m->in2=0; dk_frame(m); } int coins=1+rn()%9; for(int k=0;k<coins*(two?2:1);k++){ for(int i=0;i<6;i++){ m->in2=0x80; dk_frame(m); } for(int i=0;i<8+(int)(rn()%8);i++){ m->in2=0; dk_frame(m); } } for(int i=0;i<30;i++) dk_frame(m); for(int i=0;i<6;i++){ m->in2=two?8:4; dk_frame(m); } m->in2=0; int gd=0; while(!(R(0x6005)==3&&R(0x600A)==8)&&gd++<900) dk_frame(m); if(gd>=900) continue;
    int pos=rn()%6; R(0x6229)=22; R(0x622A)=0x73+pos; R(0x622B)=0x3A; R(0x6227)=ROM[0x3A73+pos]; if(two){ R(0x6050-0)=R(0x6050); } int k=1,in=0,hold=0,lim=60+rn()%900,t=0; int was=0;
    for(int i=0;i<9000&&R(0x6005)==3;i++){ if(hold--<=0){ in=rn()&31; if(rn()&1) in&=3; hold=rn()%30; } m->in0=m->in1=in; fr(m,k); int p=R(0x600A)==0x0C; if(p) t++; if(p&&!was) t=0; was=p; if(p&&t>lim&&R(0x6227)!=4){ R(0x600A)=0x16; R(0x6388)=0; k=2; t=0; lim=60+rn()%900; if(rn()%5==0){ R(0x60B3)=rn()%0x99; R(0x60B4)=rn()%0x99; } } if(is226(m)&&t>lim+300){ R(0x6200)=0; R(0x600A)=0x0D; R(0x639D)=0; k=3; t=0; } if(R(0x6229)>22) break; } }
  printf("starts of 22-6 checked: %lu (movies %lu, first screen %lu, after another screen %lu, after a death %lu); outside the table: %lu\n",nst,kind[0],kind[1],kind[2],kind[3],nbad);
  printf("state taken: the last pass of 02BD before the first play frame; %lu starts did not fit yet on the first pass\n",late);
  /* START_CELLS: file with "address value" (decimal), the list startCells of DK/TabRead.lean, printed by Lean: every start must have exactly these values */
  if(getenv("START_CELLS")){ FILE*f=fopen(getenv("START_CELLS"),"r"); int a,x,k=0,w=0; if(!f){ puts("no START_CELLS"); return 2; } while(fscanf(f,"%d %d",&a,&x)==2){ k++; int i=a-0x6000; if(smn[i]!=x||smx[i]!=x){ w++; printf("  startCells: %04x is %02x..%02x, the list says %02x\n",a,smn[i],smx[i],x); } } fclose(f); printf("startCells: %d cells, %d with another value in some start\n",k,w); }
  { Tab*t=tab_need("J"); printf("cells owned by M, the timer, lives or the hit record that differ between starts (all others are the same in every start):"); for(int i=0;i<0x1801;i++) if((t->has[i]&&t->cl[i]==1&&i!=0xC00)||i==0x228||i==0x22D||(i>=0x350&&i<0x355)||i==0x345) if(smn[i]!=smx[i]) printf(" %04x=%02x..%02x",i+0x6000,smn[i],smx[i]); puts(""); }
  for(int i=0;i<0x1801;i++) if(cnt[i]){ Tab*t=tab_need("MA"); printf("  %04x: %02x..%02x in %lu starts; table class %d, %02x..%02x\n",i+0x6000,mn[i],mx[i],cnt[i],t->cl[i],t->lo[i],t->hi[i]); } }
