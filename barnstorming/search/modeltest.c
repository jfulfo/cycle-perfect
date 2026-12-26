/* random play: compare the model with the emulator on every frame */
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
static uint64_t rs;static uint32_t rn(uint32_t n){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (rs>>20)%n;}
int main(int c,char**v){loadrom(v[1]);tables(v[2]);rs=strtoull(v[3],0,10)*0x9E3779B97F4A7C15ull+1;long games=atol(v[4]);
  M b;power(&b);frame(&b,IRES);S bs;m_init(&bs);bs.f=R(&b,0x81);bs.dc=R(&b,0xDC);bs.f1=R(&b,0xF1);bs.f2=R(&b,0xF2);
  long fr=0,sc=0,kn=0,gh=0,done=0,wk=0;
  for(long g=0;g<games;g++){M m=b;S s=bs;int w=rn(20);for(int i=0;i<w;i++){frame(&m,0);m_frame(&s,0);} 
    int mode=rn(5),js=0,bt=1,la=0,ra=rn(2);int n=300+rn(1500);int tgt=20+rn(106);
    for(int i=0;i<n;i++){
      if(!rn(40))ra^=1; if(mode<3){if(!rn(1+rn(12)))js=rn(4); if(!rn(30))bt=rn(2);if(!rn(30))la^=1;}
      else { if(!rn(60))tgt=(s.type&&s.xb<150)?100+rn(20):25+rn(100); if(mode==4){tgt=s.type?(s.xb>170?60:100+(g%18)):(s.x0>20?50:90);} js=s.y>tgt?1:s.y<tgt?2:0; bt=mode==4?(s.xb>70||rn(3)==0||!s.type):rn(4)>0; la=s.cd>=79||rn(50)==0; }
      int in=js|(i==0||bt?IB:0)|(la?ILA:0)|(ra?IRA:0); if(!rn(200))in|=IL|IR;
      S old=s; frame(&m,in);m_frame(&s,in);fr++;
      if(s.left!=old.left)sc++; if(s.tmr[0]>old.tmr[0]){kn++;if(s.kst==2)wk++;} for(int k=1;k<4;k++)if(s.tmr[k]>old.tmr[k])gh++;
      if(m_cmp(&s,&m,0)){printf("MISMATCH game %ld frame %d in %X idx %d\n",g,i,in,s.idx);m_cmp(&s,&m,1);return 1;}
      if(s.fin){done++;break;}
    }}
  printf("ok: %ld games %ld frames, %ld scores, %ld knocks (%ld backward), %ld goose hits, %ld finished\n",games,fr,sc,kn,wk,gh,done);}
