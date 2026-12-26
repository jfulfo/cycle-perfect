// Runs SingleStepTests (nes6502/v1) files converted to a flat text form by tests/sst2txt.py
#include "cpu.hpp"
#include <cstdio>
#include <vector>
#include <cstring>
struct T : Cpu<T> { u8 m[65536]; struct Acc{u16 a;u8 v,w;}; Acc log[16]; int n;
  u8 rd(u16 a_){ if(n<16) log[n]={a_,m[a_],0}; n++; return m[a_]; }
  void wr(u16 a_,u8 v){ m[a_]=v; if(n<16) log[n]={a_,v,1}; n++; }
  u16 brkvec(){return 0xFFFE;} };
static T t;
int main(){ long total=0,bad=0,badop[256]={0},nop[256]={0},jams=0; int op;
  // per test: op ; init pc s a x y p n (addr val)* ; final same ; ncyc (addr val w)*
  while(scanf("%d",&op)==1){ int v[6],pc,n; auto q=[&](int*r){ for(int i=0;i<6;i++) if(scanf("%d",r+i)!=1) return; };
    int I[6]; q(I); if(scanf("%d",&n)!=1) return 2; std::vector<int> ad; while(n--){int a,b; if(scanf("%d %d",&a,&b)!=2)return 2; t.m[a]=b; ad.push_back(a);}
    t.pc=I[0];t.s=I[1];t.a=I[2];t.x=I[3];t.y=I[4];t.p=I[5];t.jam=0;t.n=0;
    t.step(); bool ok=true; int F[6]; q(F);
    if(t.jam) jams++;
    if(t.pc!=F[0]||t.s!=F[1]||t.a!=F[2]||t.x!=F[3]||t.y!=F[4]||t.p!=F[5]) ok=false;
    if(scanf("%d",&n)!=1) return 2; while(n--){int a,b; if(scanf("%d %d",&a,&b)!=2)return 2; if(t.m[a]!=b) ok=false; ad.push_back(a);}
    if(scanf("%d",&n)!=1) return 2; if(n!=t.n) ok=false;
    for(int i=0;i<n;i++){int a,b,w; if(scanf("%d %d %d",&a,&b,&w)!=3)return 2; if(i<16&&(t.log[i].a!=a||t.log[i].v!=b||t.log[i].w!=w)) ok=false;}
    for(int i=0;i<t.n&&i<16;i++) t.m[t.log[i].a]=0; for(int a:ad) t.m[a]=0;
    total++; nop[op]++; if(!ok){bad++;badop[op]++;} (void)v;(void)pc; }
  printf("cases %ld, mismatches %ld, jams %ld\n",total,bad,jams); int full=0; for(int i=0;i<256;i++){ if(badop[i]) printf("  op %02X: %ld of %ld\n",i,badop[i],nop[i]); else if(nop[i]) full++; }
  printf("opcodes with every case right: %d\n",full); }
