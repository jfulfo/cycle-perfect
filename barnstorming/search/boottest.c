/* our emulator: which power-on values change the state at the first input read, and how long boot takes */
#include "emu.h"
uint8_t ROM[4096];static uint64_t r=88172645463325252ull;static uint32_t rn(void){r^=r<<13;r^=r>>7;r^=r<<17;return r>>20;}
static void boot(M*m,int timer,int rnd){memset(m,0,sizeof *m);m->S=0xFD;m->P=0x34;m->interval=1024;m->timer=timer;for(int i=0;i<2;i++){m->p[i].div=m->p[i].pend=1;m->p[i].chg=-1;}setin(m,0);
  if(rnd){for(int i=0;i<128;i++)m->ram[i]=rn();m->A=rn();m->X=rn();m->Y=rn();m->S=rn();m->P=rn();m->hctr=(rn()%76)*3;for(int i=0;i<2;i++){m->p[i].c=rn()%160;m->p[i].grp=rn();m->p[i].nusiz=rn();m->p[i].hm=rn()&0xF0;}m->pf0=rn();m->pf1=rn();m->pf2=rn();}
  m->PC=ROM[0xFFC]|ROM[0xFFD]<<8;tosync(m);}
int main(int c,char**v){loadrom(v[1]);M a;boot(&a,0,0);long bad=0,n=0;
  for(int t=0;t<256;t++){M b;boot(&b,t,0);if(t%32==0||t==255)printf("timer %3d: first input read after %6.2f frames of 262 lines\n",t,b.cyc/(76.0*262));
    for(int k=0;k<40;k++){M q;boot(&q,t,1);n++;if(memcmp(q.ram,b.ram,128)){if(!bad)for(int i=0;i<128;i++)if(q.ram[i]!=b.ram[i])printf("  differs at %02X: %02X %02X\n",i+128,q.ram[i],b.ram[i]);bad++;}
      if(k==0&&memcmp(b.ram,a.ram,128)){printf("timer %d changes RAM at first input read\n",t);} } }
  printf("%ld random power-ons (all RAM, A X Y S P, TIA registers, line position): %ld with different RAM at the first input read\n",n,bad);}
