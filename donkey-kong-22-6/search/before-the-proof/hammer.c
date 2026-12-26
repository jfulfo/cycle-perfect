// Can a hammer ever smash one of the two hazard squares beside Kong?  Exhaustive answer.
// 1. All geometric states of Jumpman as in geo.c (rivet set replaced by "any one rivet may be missing on any frame", which
//    covers every rivet set), but with the squares absent, so that more is reachable.
// 2. On every jump frame that makes the grab test (6214 = 13 hex, before the top of a jump started on a floor) the ROM is run and its answer
//    compared with the hit-box formula.  This gives every way to take a hammer.
// 3. From there, all states with a hammer: every input, every single missing rivet, both swing positions, both facings,
//    expiry at any time.  Each step is executed by the ROM with both squares present and compared with the model.
// Enemies are left out: they can only kill Jumpman or start a pause.
#include <omp.h>
#include "dk.h"
#include "mk226.h"
#include "model.h"
#include "key.h"
static M base; static S*st; static u32 n,cap; static u32*idx; static u64 im;
static u32 find(const S*s,int add){ u64 i=key(s)&im; while(idx[i]){ if(!memcmp(&st[idx[i]-1],s,sizeof(S))) return idx[i]-1; i=(i+1)&im; } if(!add) return ~0u; if(n==cap){ cap*=2; st=realloc(st,cap*sizeof(S)); } if(n*1.3>im){ puts("full"); exit(3);} st[n]=*s; idx[i]=++n; return n-1; }
static const int ins[8]={0,I_R,I_L,I_U,I_D,I_J,I_J|I_R,I_J|I_L};
// step under mask variant v (0 = all present, 1..8 = rivet v-1 missing); returns the rivet removed or -1
static int step(S*s,int in,int v){ u8 m0=v?0xff&~(1<<(v-1)):0xff; s->mask=m0; mstep(s,in); int e=-1; if(s->mask!=m0) e=__builtin_ctz(m0&~s->mask); s->mask=0xff; canon(s); return e; }
static M mm[8]; static u64 rr[8];
static inline u32 rn(int t){ u64 x=rr[t]; x^=x<<13; x^=x>>7; x^=x<<17; rr[t]=x; return x>>16; }
#define G(a) (m->ram[(a)-0x6000])
typedef struct { u8 sq,h,k,l6394,l6395,face; int f; } H; // sq: hazard squares present; h: 0 none, 1 grabbed in this jump (6218), 2 held (6217); k: which hammer
typedef struct { u8 h17,h18,ex[2],act[2],hit,sq[2],hx,hy; } HO;
static int romstep(int th,const S*p,int in,S*out,const H*h,HO*o){ M*m=&mm[th]; 
  // template RAM is restored for everything the routine can touch
  memcpy(m->ram+0x200,base.ram+0x200,0x700); memcpy(m->ram,base.ram,0x100); 
  for(int i=0;i<8;i++){ int b=(p->mask>>i)&1,off=(i&1?0x12B:0x2CB)+5*(i>>1); G(0x6292+i)=b; if(b){ m->vid[off]=base.vid[off]; m->vid[off-1]=base.vid[off-1]; m->vid[off+1]=base.vid[off+1]; } else m->vid[off]=m->vid[off-1]=m->vid[off+1]=0x10; }
  G(0x6290)=__builtin_popcount(p->mask); G(0x6291)=p->ind;
  u32 j=rn(th),k=rn(th),l=rn(th);
  G(0x6200)=1; G(0x6203)=p->x; G(0x6205)=p->y; G(0x6215)=p->onl; G(0x6222)=p->tog; G(0x620F)=p->mv; G(0x621E)=p->land; G(0x6220)=p->far; G(0x6216)=p->jmp;
  if(p->jmp){ G(0x6204)=p->xf;G(0x6206)=p->yf;G(0x6210)=p->dxh;G(0x6211)=p->dxl;G(0x6212)=p->vh;G(0x6213)=p->vl;G(0x6214)=p->t;G(0x621F)=p->apex;G(0x620E)=p->y0; }
  else { G(0x6204)=j;G(0x6206)=j>>8;G(0x6210)=j>>16;G(0x6211)=j>>24;G(0x6212)=k;G(0x6213)=k>>8;G(0x6214)=k>>16;G(0x620E)=k>>24;G(0x621F)=0; }
  if(p->onl){ G(0x621A)=0; G(0x621B)=p->lt; G(0x621C)=p->lb; } else { G(0x621A)=l; G(0x621B)=l>>8; G(0x621C)=l>>16; }
  G(0x620B)=l>>4; G(0x620C)=l>>12; G(0x6224)=l&1; { static const u8 an[4]={0,1,2,4}; G(0x6202)=an[(l>>1)&3]; } G(0x6207)=(l>>24)&0x8F;
  u32 q=rn(th); G(0x6018)=q; G(0x6019)=q>>8; G(0x601A)=q>>16; G(0x6390)=(q>>24)&0x7f; G(0x6391)=j&1; G(0x62B4)=2+(k&127); G(0x6380)=1+(l%5); G(0x63A0)=0; G(0x639A)=0;
  if(!h->sq) G(0x64A0)=G(0x64C0)=0; // both hammers hang in the template
  G(0x6217)=h->h==2; G(0x6218)=h->h==1; if(h->h){ G(0x6681+16*h->k)=1; if(h->h==2){ G(0x6394)=h->l6394; G(0x6395)=h->l6395; } { int down=(l>>3)&1; G(0x6683+16*h->k)=p->x+(down?((l>>4)&1?0x10:0xF0):0); G(0x6685+16*h->k)=p->y+(down?0:0xF0); G(0x6689+16*h->k)=down?5:6; G(0x668A+16*h->k)=down?6:3; } /* where the previous frame left it */ } if(h->f) G(0x6207)=(G(0x6207)&0x7f)|h->face;
  G(0x6340)=0; G(0x6225)=0; G(0x6386)=0;
  // stop deployment of fires: 6380 decides interval, avoid the deployment frame by odd frame counter
  G(0x601A)|=1;
  G(0x6010)=(in&15)|((in&16)?0x80:0); G(0x6011)=in; G(0x600A)=0x0C;
  Z80*z=&m->z; z->sp.w=0x6BF0; m->ram[0xBF0]=0xFF; m->ram[0xBF1]=0x4F; z->pc.w=0x197A; int g=0; while(z->pc.w!=0x4FFF){ z80_step(m); if(++g>200000) return -1; }
  S s; memset(&s,0,sizeof s); s.x=G(0x6203);s.xf=G(0x6204);s.y=G(0x6205);s.yf=G(0x6206);s.dxh=G(0x6210);s.dxl=G(0x6211);s.vh=G(0x6212);s.vl=G(0x6213);s.t=G(0x6214);s.jmp=G(0x6216);s.land=G(0x621E);s.apex=G(0x621F);s.far=G(0x6220);s.onl=G(0x6215);s.tog=G(0x6222);s.mv=G(0x620F);s.lt=G(0x621B);s.lb=G(0x621C);s.y0=G(0x620E);s.ind=G(0x6291); for(int i=0;i<8;i++) if(G(0x6292+i)) s.mask|=1<<i; s.alive=G(0x6200);
  // VRAM must agree with the rivet flags; count must agree with 6290
  if(G(0x6290)!=__builtin_popcount(s.mask)) return -2;
  for(int i=0;i<8;i++){ int off=(i&1?0x12B:0x2CB)+5*(i>>1); int b=(s.mask>>i)&1; if(b? (m->vid[off]!=base.vid[off]||m->vid[off-1]!=base.vid[off-1]):(m->vid[off]!=0x10||m->vid[off-1]!=0x10||m->vid[off+1]!=0x10)) return -3; }
  o->h17=G(0x6217); o->h18=G(0x6218); for(int i=0;i<2;i++){ o->ex[i]=G(0x6680+16*i); o->act[i]=G(0x6681+16*i); o->sq[i]=G(0x64A0+32*i); } o->hit=G(0x6350); o->hx=G(0x6683+16*h->k); o->hy=G(0x6685+16*h->k);
  *out=s; return G(0x600A); }

typedef struct { S s; u8 h,k; } T; static T*q; static u32 nq,capq;
static u32*hi; static void hadd(const T*t){ u64 i=(key(&t->s)*31+t->h*7+t->k)&im; while(hi[i]){ if(!memcmp(&q[hi[i]-1],t,sizeof *t)) return; i=(i+1)&im; } if(nq==capq){ capq*=2; q=realloc(q,capq*sizeof *q); } q[nq]=*t; hi[i]=++nq; }
#define G0(a) (base.ram[(a)-0x6000])
static int ov(int d,int l,int w){ d=d<0?-d:d; return d-l-w<0; }
int main(int c,char**argv){ rom_load(); mk_start(&base,22,5,0,0,0x80); for(int r=2;r<32;r++) for(int k=0;k<32;k++) TILE0[r][k]=base.vid[(31-k)*32+r]; for(int i=0;i<8;i++){ mm[i]=base; rr[i]=0x1234567+i*0x9E3779B97F4A7C15ull; } use_squares=0;
  cap=1<<22; st=malloc(cap*sizeof(S)); im=(1<<25)-1; idx=calloc(im+1,4); S s0=START; canon(&s0); find(&s0,1); for(u32 i=0;i<n;i++){ int k=(st[i].jmp||st[i].land)?1:8; for(int j=0;j<k;j++) for(int v=0;v<9;v++){ S x=st[i]; step(&x,ins[j],v); if(x.alive) find(&x,1); } }
  printf("geometric states without squares: %u\n",n); fflush(stdout); hi=calloc(im+1,4); capq=1<<16; q=malloc(capq*sizeof *q);
  u64 tests=0,bad=0,grab=0,runs=0; int gy[2][2]={{255,0},{255,0}};
  for(u32 i=0;i<n;i++) if(st[i].jmp&&st[i].t==0x12&&st[i].apex==0) for(int v=0;v<9;v++){ S p=st[i],a=p,b; p.mask=v?0xff&~(1<<(v-1)):0xff; a=p; mstep(&a,0); if(!a.alive||!a.jmp||a.apex||a.t!=0x13) continue;
    int k=-1; for(int j=1;j>=0;j--) if(ov(abs((int)a.y-G0(0x6685+16*j))+1,8,G0(0x668A+16*j))&&ov((int)a.x-G0(0x6683+16*j),4,G0(0x6689+16*j))) k=j;
    for(int sq=0;sq<2;sq++){ if(sq&&k<0) continue; H h={.sq=sq}; HO o; int r=romstep(0,&p,rn(0)&31,&b,&h,&o); runs++; tests++; canon(&b); S c=a; canon(&c); int ok=r==0x0C&&!memcmp(&b,&c,sizeof b)&&o.h18==(k>=0)&&!o.h17&&!o.hit&&(k<0||(o.act[k]==1&&!o.act[1-k])); if(!ok){ if(bad++<5) printf("BAD grab x %02x y %02x k %d: r %02x 6218 %d 6217 %d hit %d\n",a.x,a.y,k,r,o.h18,o.h17,o.hit); } }
    if(k>=0){ grab++; if(a.y<gy[k][0])gy[k][0]=a.y; if(a.y>gy[k][1])gy[k][1]=a.y; S c=a; c.mask=0xff; canon(&c); T t; memset(&t,0,sizeof t); t.s=c; t.h=1; t.k=k; hadd(&t); } }
  printf("grab tests run on the ROM: %lu; grabs %lu (distinct states %u); hammer 0 taken at y %02x..%02x, hammer 1 at y %02x..%02x; bad %lu\n",tests,grab,nq,gy[0][0],gy[0][1],gy[1][0],gy[1][1],bad); fflush(stdout);
  // all states with a hammer, by the model (a landing with 6217 set, that is after a fall with the hammer in hand, copies 6218=0 into 6217: "stale")
  u64 stale=0,dead=0,expired=0,notgeo=0; int miny[2][3]; for(int i=0;i<6;i++) miny[i/3][i%3]=255; int ladder=0,floors[256]={0};
  for(u32 i=0;i<nq;i++){ T t=q[i]; S p0=t.s; if(p0.y<miny[t.k][t.h]) miny[t.k][t.h]=p0.y; if(p0.onl) ladder++; if(!p0.jmp) floors[p0.y]++; int air=p0.jmp||p0.land;
    for(int v=0;v<9;v++) for(int in=0;in<(air?1:32);in++){ S a=p0; a.mask=v?0xff&~(1<<(v-1)):0xff; mstep(&a,t.h==2?in&3:in); if(!a.alive) continue; canon(&a); a.mask=0xff; if(find(&a,0)==~0u) notgeo++;
      T u; memset(&u,0,sizeof u); u.s=a; u.k=t.k; u.h=t.h; if(p0.land==1&&!p0.jmp){ if(t.h==2){ stale++; continue; } u.h=2; } hadd(&u); } }
  printf("states with a hammer: %u; on a ladder: %d; hammer lost by landing safely after a fall with it in hand: %lu; outside the hammer-free graph: %lu\n",nq,ladder,stale,notgeo); fflush(stdout);
  // is "stale" real?  Here the rivet set is kept and only shrinks, as in the game: every grounded hammer state, all 256 sets, all inputs, followed through the whole flight
  u64 fl=0,safe=0,die=0; T ex; for(u32 i=0;i<nq;i++){ T t=q[i]; if(t.s.jmp||!(t.h==2||t.s.land==1)) continue; for(int m=0;m<256;m++) for(int in=0;in<4;in++){ S a=t.s; a.mask=m; mstep(&a,in); if(!a.alive||!a.jmp) continue; fl++; int fr=0; while(a.alive&&a.jmp&&fr++<5000) mstep(&a,0); if(!a.alive) die++; else { safe++; ex=t; } } }
  printf("falls with the hammer in hand, rivet set kept: %lu; fatal %lu; survived %lu\n",fl,die,safe); if(safe) printf("  example from x %02x y %02x hammer %d\n",ex.s.x,ex.s.y,ex.k); fflush(stdout); if(c>1) return 0;
  int margin=999; T mt; int mhx=0,mhy=0;
  #pragma omp parallel for num_threads(3) schedule(dynamic,64) reduction(+:runs,bad,dead,expired)
  for(u32 i=0;i<nq;i++){ int th=omp_get_thread_num(); T t=q[i]; S p0=t.s; int air=p0.jmp||p0.land;
    for(int v=0;v<9;v++) for(int ii=0;ii<(air?1:32);ii++) for(int sw=0;sw<(t.h==1?1:4);sw++) for(int f=0;f<2;f++){ int in=air?(int)(rn(th)&31):ii; // sw: raised, lowered, expiring now, last raised frame before the lowered half
        S p=p0,a,b; p.mask=v?0xff&~(1<<(v-1)):0xff; a=p; mstep(&a,t.h==2?in&3:in); static const u8 L4[4]={0x00,0x08,0xFF,0x07},L5[4]={0,1,1,1}; H h={.sq=1,.h=t.h,.k=t.k,.l6394=L4[sw],.l6395=L5[sw],.f=1,.face=f?0x80:0}; HO o; int r=romstep(th,&p,in,&b,&h,&o); runs++;
        int landed=p.land==1&&!p.jmp; int e17=t.h==2,e18=t.h==1; if(landed) e17=e18; if(e17) e18=0; int gone=0; if(e17&&t.h==2&&sw==2){ e17=0; gone=1; expired++; }
        S c=a; canon(&c); if(!a.alive){ dead++; if(r!=0x0D) bad++; continue; } canon(&b);
        int ok=r==0x0C&&!memcmp(&b,&c,sizeof b)&&o.h17==e17&&o.h18==e18&&!o.hit&&o.sq[0]==1&&o.sq[1]==1&&o.act[t.k]==!gone&&o.ex[t.k]==!gone; if(!ok&&bad++<5){
          #pragma omp critical
          printf("BAD hammer %d state %d from x %02x y %02x in %02x sw %d: r %02x x %02x y %02x (model %02x %02x) 6217 %d/%d 6218 %d/%d hit %d act %d ex %d\n",t.k,t.h,p.x,p.y,in,sw,r,b.x,b.y,c.x,c.y,o.h17,e17,o.h18,e18,o.hit,o.act[t.k],o.ex[t.k]); }
        if(!gone&&o.act[t.k]){ int H9=mm[th].ram[0x689+16*t.k],HA=mm[th].ram[0x68A+16*t.k]; for(int z=0;z<2;z++){ int zx=G0(0x64A3+32*z),zy=G0(0x64A5+32*z),my=abs(o.hy-zy)+1-HA-G0(0x64AA+32*z),mx=abs(o.hx-zx)-H9-G0(0x64A9+32*z); int g=mx>my?mx:my; if(g<margin){
          #pragma omp critical
          if(g<margin){ margin=g; mt=t; mhx=o.hx; mhy=o.hy; } } } } } }
  printf("each step from them run on the ROM, both squares present: %lu runs, %lu mismatches (Jumpman, hammer flags, squares, no hit); deaths %lu, expiries %lu\n",runs,bad,dead,expired);
  for(int k=0;k<2;k++) printf("hammer %d: highest Jumpman gets: y %02x while still in the grabbing jump, y %02x while it is held\n",k,miny[k][1],miny[k][2]);
  printf("floors on which Jumpman stands with a hammer:"); for(int i=0;i<256;i++) if(floors[i]) printf(" %02x",i); puts("");
  printf("closest hit box: %d pixel(s) short of touching a square; hammer at %02x %02x, Jumpman from x %02x y %02x, state %d\n",margin+1,mhx,mhy,mt.s.x,mt.s.y,mt.h); return bad!=0; }
