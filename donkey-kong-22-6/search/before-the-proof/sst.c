// SingleStepTests runner: input is a text stream produced by sstconv.py
#include <stdio.h>
#include <stdlib.h>
#include "z80.h"
typedef struct { Z80 z; u8 mem[65536]; int inport,inval; int outport,outval; } M;
static inline u8 RD(M*m,u16 a){return m->mem[a];} static inline void WR(M*m,u16 a,u8 v){m->mem[a]=v;}
static inline u8 IN(M*m,u16 a){m->inport=a;return m->inval;} static inline void OUT(M*m,u16 a,u8 v){m->outport=a;m->outval=v;}
#include "z80core.inc"
static M m;
static int g(void){int x; if(scanf("%d",&x)!=1) exit(printf("DONE\n")*0); return x;}
static void load(Z80*z){ z->pc.w=g();z->sp.w=g();z->af.b.h=g();z->bc.b.h=g();z->bc.b.l=g();z->de.b.h=g();z->de.b.l=g();z->af.b.l=g();z->hl.b.h=g();z->hl.b.l=g();z->i=g();z->r=g();z->ei=g();z->wz.w=g();z->ix.w=g();z->iy.w=g();z->af2.w=g();z->bc2.w=g();z->de2.w=g();z->hl2.w=g();z->im=g();z->q=g();z->iff1=g();z->iff2=g(); z->halt=0; }
int main(){ z80_tables(); char name[64]; int nt=0,bad=0,shown=0;
  while(scanf("%63s",name)==1){ Z80 e; memset(&m.z,0,sizeof m.z); memset(&e,0,sizeof e); load(&m.z); int n=g(); int ad[64],k=0; while(n--){int a=g(),v=g(); m.mem[a]=v; ad[k++]=a;}
    int hp=g(); m.inval=0; int iop=-1,iov=-1,iod=0; if(hp){iop=g();iov=g();iod=g(); if(!iod) m.inval=iov;} m.outport=m.outval=-1; m.inport=-1;
    int cyc=g(); load(&e); n=g(); int c=z80_step(&m); int ok=(c==cyc); if(!ok&&shown<20) printf("%s cyc %d exp %d\n",name,c,cyc),shown++;
    while(n--){int a=g(),v=g(); if(m.mem[a]!=v) {ok=0; if(shown<20) printf("%s mem %04x %02x exp %02x\n",name,a,m.mem[a],v),shown++;} }
    if(m.z.halt) { m.z.halt=0; m.z.pc.w++; }
    if(iod&&(m.outport!=iop||m.outval!=iov)) ok=0;
    if(hp&&!iod&&m.inport!=iop) ok=0;
    #define CK(f) if(m.z.f!=e.f){ ok=0; if(shown<20) printf("%s " #f " %x exp %x\n",name,m.z.f,e.f),shown++; }
    CK(pc.w)CK(sp.w)CK(af.w)CK(bc.w)CK(de.w)CK(hl.w)CK(ix.w)CK(iy.w)CK(wz.w)CK(af2.w)CK(bc2.w)CK(de2.w)CK(hl2.w)CK(i)CK(r)CK(im)CK(iff1)CK(iff2)CK(q)CK(ei)
    nt++; bad+=!ok; while(k--) m.mem[ad[k]]=0; }
  printf("tests %d bad %d\n",nt,bad); return bad!=0; }
