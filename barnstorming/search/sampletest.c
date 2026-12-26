/* one-step equivalence test on states sampled from the searches: put the state in the emulator's RAM,
   run one full frame there and one model step, compare everything. */
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
static uint64_t rs;static uint32_t rn(uint32_t n){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (rs>>20)%n;}
int main(int c,char**v){loadrom(v[1]);tables(v[2]);FILE*f=fopen(v[3],"rb");int part=atoi(v[4]),parts=atoi(v[5]);rs=part*0x9E3779B97F4A7C15ull+77;
  M b;power(&b);frame(&b,IRES);frame(&b,IB);S s;long n=0,i=0,bad=0,knock=0,score=0,gh=0;
  while(fread(&s,sizeof s,1,f)==1){ if(i++%parts!=part)continue; M m=b;
    if(rn(2)){ s.dx=(uint8_t)((int)rn(5)-1); s.gf=rn(8); s.gi=rn(16); for(int k=1;k<4;k++){s.gt[k]=rn(4)?4:0;s.gx[k]=(s.gf>>(3-k)&1)?rn(0xA1):0;s.gc[k]=(s.gx[k]&&s.gx[k]<ROM[0xD06+s.gt[k]])?s.gt[k]:0;s.gn[k]=rn(4);s.ga[k]=0;s.tmr[k]=rn(4)?0:rn(48);} s.dc=rn(8);s.f1=ROM[0xEBA+s.dc];s.f2=(s.f&1)?0x20:0; }
#define P(a,x) R(&m,a)=(x)
    P(0x81,s.f);P(0x8F,s.y);P(0xD5,s.vy);P(0xD6,s.vx);P(0xD7,s.dy);P(0xD8,s.dx);P(0xD9,s.fy);P(0xDA,s.fx);P(0xE8,s.x0);P(0xDF,s.xb);P(0xF3,s.type);P(0xA4,s.idx);
    P(0xAA,s.kst);P(0xAB,s.fallT);P(0xD2,s.cd);P(0xD3,s.left);P(0xB0,s.fin?0xFF:0);P(0xCF,s.on);P(0xD0,s.gf);P(0xA5,s.gi);P(0xDC,s.dc);P(0xF1,s.f1);P(0xF2,s.f2);P(0x90,s.pa);P(0x91,s.wa);
    P(0xB5,0);P(0xB6,1);P(0xB7,1);P(0xB8,0); P(0xF4,s.idx==0?0:0xFF);
    for(int k=0;k<4;k++){P(0xB1+k,s.hit[k]?0x80:0);P(0xAC+k,s.tmr[k]);} for(int k=1;k<4;k++){P(0xE8+k,s.gx[k]);P(0xE0+k,s.gc[k]);P(0xC2+k,s.gn[k]);P(0xC5+k,s.gt[k]);P(0xED+k,s.ga[k]);}
    int in=rn(4)|(rn(2)?IB:0)|(rn(4)?0:ILA)|(rn(2)?IRA:0); S o=s; frame(&m,in);m_frame(&s,in);n++;
    if(s.left!=o.left)score++; if(s.tmr[0]>o.tmr[0])knock++; for(int k=1;k<4;k++)if(s.tmr[k]>o.tmr[k])gh++;
    if(m_cmp(&s,&m,0)){ if(bad++<3){printf("MISMATCH sample %ld in %X y %d x0 %d xb %d type %d\n",i,in,o.y,o.x0,o.xb,o.type);m_cmp(&s,&m,1);} } }
  printf("part %d: %ld states, %ld mismatches (%ld scores, %ld knocks, %ld goose hits exercised)\n",part,n,bad,score,knock,gh);return bad!=0;}
