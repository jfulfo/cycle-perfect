// Follow enemy-free seven-rivet routes with waiting allowed (work/good7s.dat, from good2.c) with the real enemies, beam search.
#include "model.h"
#include "key.h"
static S r7_get(M*m){ S s; memset(&s,0,sizeof s); s.x=G(m,0x6203);s.xf=G(m,0x6204);s.y=G(m,0x6205);s.yf=G(m,0x6206);s.dxh=G(m,0x6210);s.dxl=G(m,0x6211);s.vh=G(m,0x6212);s.vl=G(m,0x6213);s.t=G(m,0x6214);s.jmp=G(m,0x6216);s.land=G(m,0x621E);s.apex=G(m,0x621F);s.far=G(m,0x6220);s.onl=G(m,0x6215);s.tog=G(m,0x6222);s.mv=G(m,0x620F);s.lt=G(m,0x621B);s.lb=G(m,0x621C);s.y0=G(m,0x620E);s.ind=G(m,0x6291);for(int i=0;i<8;i++) if(G(m,0x6292+i)) s.mask|=1<<i; s.alive=G(m,0x6200); return s; }
static u64*gk7; static u16*gb7; static u64 gm7;
static void r7_init(const u8*vid){ for(int r=2;r<32;r++) for(int k=0;k<32;k++) TILE0[r][k]=vid[(31-k)*32+r]; FILE*f=fopen("work/good7s.dat","rb"); if(!f){ puts("work/good7s.dat missing: run bin/good2"); exit(2);} fseek(f,0,2); long n=ftell(f)/(2+sizeof(S)); fseek(f,0,0); gm7=1; while(gm7<(u64)n*2) gm7*=2; gk7=calloc(gm7,8); gb7=malloc(gm7*2); gm7--; u16 b; S s; while(fread(&b,2,1,f)==1&&fread(&s,sizeof s,1,f)==1){ u64 k=key(&s),i=k&gm7; while(gk7[i]) i=(i+1)&gm7; gk7[i]=k; gb7[i]=b; } fclose(f); }
static int r7_b(u64 k){ u64 i=k&gm7; while(gk7[i]){ if(gk7[i]==k) return gb7[i]; i=(i+1)&gm7; } return -1; }
typedef struct { M m; int par; u8 in; u64 k; int sc; u8 fin; } T7;
// m0: first play frame of 22-6. returns the play frame of the seventh rivet (0 = not reached); inputs in out; *best = most rivets seen
static int r7_run(const M*m0,int BW,int LIM,u64 seed,u8*out,int*best){ T7*cur=malloc(BW*sizeof(T7)),*ch=malloc(BW*8L*sizeof(T7)); int nb=1,res=0; cur[0].m=*m0; cur[0].fin=0; *best=0; int**pa=calloc(1300,sizeof(int*)); u8**ia=calloc(1300,sizeof(u8*)); int*ord=malloc(BW*8*sizeof(int)); int*cell=malloc(BW*8*sizeof(int));
  static const int ins[8]={0,I_R,I_L,I_U,I_D,I_J,I_J|I_R,I_J|I_L}; int dd;
  for(dd=1;dd<1250&&nb&&!res;dd++){ int nn=0; for(int j=0;j<nb&&!res;j++){ S p=r7_get(&cur[j].m); int air=p.jmp||p.land; for(int q=0;q<(air?1:8);q++){
        S pm=p; mstep(&pm,ins[q]); canon(&pm); u64 k=key(&pm); int b=cur[j].fin?0:r7_b(k); if(!cur[j].fin&&(b<0||dd+b>LIM)) continue; // fin: already in the last flight int dup=0; for(int z=0;z<nn;z++) if(ch[z].k==k&&++dup>=3) break; if(dup>=3) continue;
        T7*t=&ch[nn]; t->m=cur[j].m; M*m=&t->m; m->in0=ins[q]; m->in2=0; dk_frame(m); if(G(m,0x600A)!=0x0C) continue; S g=r7_get(m); int r=8-__builtin_popcount(g.mask); if(r>*best) *best=r; canon(&g); if(key(&g)!=k&&r<7) continue; t->par=j; t->in=ins[q]; t->k=k; t->fin=b==0; t->sc=(dd+b)*2+(int)(mix(seed*977+dd*4099ull+nn)%40);
        if(r>=7){ res=dd; out[dd-1]=ins[q]; int x=j; for(int e=dd-1;e>=1;e--){ out[e-1]=ia[e][x]; x=pa[e][x]; } break; } nn++; } }
    if(res) break; for(int i=0;i<nn;i++) ord[i]=i; for(int i=1;i<nn;i++){ int o=ord[i],j=i; while(j>0&&ch[ord[j-1]].sc>ch[o].sc){ ord[j]=ord[j-1]; j--; } ord[j]=o; }
    int nk=0; pa[dd]=malloc(BW*sizeof(int)); ia[dd]=malloc(BW); for(int q=0;q<nn&&nk<BW;q++){ T7*t=&ch[ord[q]]; int c=(G(&t->m,0x6203)>>2)|(G(&t->m,0x6205)>>2)<<6; int k=0; for(int z=0;z<nk;z++) if(cell[z]==c) k++; if(k>=BW/8+2) continue; cell[nk]=c; pa[dd][nk]=t->par; ia[dd][nk]=t->in; cur[nk++]=*t; } nb=nk; }
  for(int e=0;e<1300;e++){ free(pa[e]); free(ia[e]); } free(pa); free(ia); free(ord); free(cell); free(cur); free(ch); return res; }
