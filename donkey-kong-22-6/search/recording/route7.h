// Follow the enemy-free fastest seven-rivet routes (work/good7.dat, from good.c) with the real enemies: beam of at most BW machines.
#include "model.h"
#include "key.h"
static S r7_get(M*m){ S s; memset(&s,0,sizeof s); s.x=G(m,0x6203);s.xf=G(m,0x6204);s.y=G(m,0x6205);s.yf=G(m,0x6206);s.dxh=G(m,0x6210);s.dxl=G(m,0x6211);s.vh=G(m,0x6212);s.vl=G(m,0x6213);s.t=G(m,0x6214);s.jmp=G(m,0x6216);s.land=G(m,0x621E);s.apex=G(m,0x621F);s.far=G(m,0x6220);s.onl=G(m,0x6215);s.tog=G(m,0x6222);s.mv=G(m,0x620F);s.lt=G(m,0x621B);s.lb=G(m,0x621C);s.y0=G(m,0x620E);s.ind=G(m,0x6291);for(int i=0;i<8;i++) if(G(m,0x6292+i)) s.mask|=1<<i; s.alive=G(m,0x6200); return s; }
static void r7_init(M*base){ for(int r=2;r<32;r++) for(int k=0;k<32;k++) TILE0[r][k]=base->vid[(31-k)*32+r]; FILE*f=fopen("work/good7.dat","rb"); if(!f){ puts("work/good7.dat missing: run bin/good"); exit(2);} u32 d; S s; hs_init(16); while(fread(&d,4,1,f)==1&&fread(&s,sizeof s,1,f)==1) hs_insert(key(&s)^mix(d+1)); fclose(f); }
typedef struct { M m; u8 mv[1300]; } T7;
// m0: first play frame of 22-6. returns the number of play frames to the seventh rivet (0 = not reached); inputs in out; *best = most rivets seen
static int r7_run(const M*m0,int BW,u64 seed,u8*out,int*best){ T7*b[2]; b[0]=malloc(BW*sizeof(T7)); b[1]=malloc(BW*sizeof(T7)); u64*ks=malloc(BW*8); int nb=1,cur=0,res=0; b[0][0].m=*m0; *best=0;
  static const int ins[8]={0,I_R,I_L,I_U,I_D,I_J,I_J|I_R,I_J|I_L};
  for(int dd=1;dd<1250&&nb&&!res;dd++){ int nn=0; int rot=mix(seed+dd)%nb; for(int j0=0;j0<nb&&!res;j0++){ int j=(j0+rot)%nb; S p=r7_get(&b[cur][j].m); int air=p.jmp||p.land; for(int q=0;q<(air?1:8);q++){ if(nn==BW) break;
        S pm=p; mstep(&pm,ins[q]); canon(&pm); if(!hs_has(key(&pm)^mix(dd+1))) continue; T7*t=&b[cur^1][nn]; *t=b[cur][j]; M*m=&t->m; m->in0=ins[q]; t->mv[dd-1]=ins[q]; dk_frame(m); if(G(m,0x600A)!=0x0C) continue; S g=r7_get(m); int r=8-__builtin_popcount(g.mask); if(r>*best) *best=r; canon(&g); u64 k=key(&g); if(k!=key(&pm)) continue;
        if(r>=7){ memcpy(out,t->mv,dd); res=dd; break; } ks[nn]=k; int dup=0; for(int z=0;z<nn;z++) if(ks[z]==k) dup++; if(dup<2) nn++; } }
    cur^=1; nb=nn; }
  free(b[0]); free(b[1]); free(ks); return res; }
