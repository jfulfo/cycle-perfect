#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct{uint8_t A,X,Y,S,P;uint16_t PC;int jam;uint8_t*mem;int n;struct{uint16_t a;uint8_t v,w;}log[32];}M;
static uint8_t rd(M*m,uint16_t a){uint8_t v=m->mem[a];if(m->n<32){m->log[m->n].a=a;m->log[m->n].v=v;m->log[m->n].w=0;}m->n++;return v;}
static void wr(M*m,uint16_t a,uint8_t v){m->mem[a]=v;if(m->n<32){m->log[m->n].a=a;m->log[m->n].v=v;m->log[m->n].w=1;}m->n++;}
#include "cpu.h"
/* line: op  pc s a x y p nr (addr val)*  pc s a x y p nr (addr val)* nc (addr val w)* */
int main(){static uint8_t mem[65536];static long ok[256],bad[256];int op;
 while(scanf("%d",&op)==1){M m={0};m.mem=mem;int pc,s,a,x,y,p,n;
  if(scanf("%d%d%d%d%d%d%d",&pc,&s,&a,&x,&y,&p,&n)!=7)return 2;
  for(int i=0;i<n;i++){int d,v;if(scanf("%d%d",&d,&v)!=2)return 2;mem[d]=v;}
  m.PC=pc;m.S=s;m.A=a;m.X=x;m.Y=y;m.P=p;step(&m);
  if(scanf("%d%d%d%d%d%d%d",&pc,&s,&a,&x,&y,&p,&n)!=7)return 2;
  int g=!m.jam&&m.PC==pc&&m.S==s&&m.A==a&&m.X==x&&m.Y==y&&m.P==p;
  for(int i=0;i<n;i++){int d,v;if(scanf("%d%d",&d,&v)!=2)return 2;if(mem[d]!=v)g=0;}
  int c;if(scanf("%d",&c)!=1)return 2;if(c!=m.n)g=0;
  for(int i=0;i<c;i++){int d,v,w;if(scanf("%d%d%d",&d,&v,&w)!=3)return 2;if(i<m.n&&(m.log[i].a!=d||m.log[i].v!=v||m.log[i].w!=w))g=0;}
  if(g)ok[op]++;else{if(!bad[op])printf("first fail op %02X\n",op);bad[op]++;}}
 long O=0,B=0;int no=0;for(int i=0;i<256;i++){O+=ok[i];B+=bad[i];if(ok[i]||bad[i])no++;if(bad[i])printf("op %02X bad %ld ok %ld\n",i,bad[i],ok[i]);}
 printf("opcodes %d ok %ld bad %ld\n",no,O,B);return B!=0;}
