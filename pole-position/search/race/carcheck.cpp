// carcheck REF : the car model against every recorded frame of qualifying and race, one tick each
#include "machine.hpp"
#include "car.hpp"
int main(int n,char**a){ static u16 r1[0x4000],r2[0x4000],m[0x1800],p[0x1800]; std::string h=getenv("PPROMS")?getenv("PPROMS"):"roms"; if(!loadRoms(h.c_str(),"poleposa2",r1,r2))return 2; Rules R=rulesFrom(r1);
  FILE*f=fopen((std::string(a[1])+".ram").c_str(),"rb"); auto rd=[&](u16*q){ static u8 b[0x3000]; if(fread(b,1,0x3000,f)!=0x3000)return false; for(int i=0;i<0x1800;i++)q[i]=b[2*i]<<8|b[2*i+1]; return true;};
  auto W=[](u16*q,u16 A){return q[(A-0x8000)>>1];}; long k=0,ok[2]={0,0},bad[2]={0,0},skipped=0; int shown=0; long skids=0,off=0; rd(p);
  while(rd(m)){k++; int s=W(p,0x8014),t=W(m,0x8014); if(W(p,0x8012)==3&&(s==4||s==8)&&s==t&&W(m,0x8012)==3&&W(p,0x81f8)==0){ bool q=s==4; 
      if(W(p,0x81a6)||W(m,0x81a6)||W(p,0x8204)==0||W(m,0x8c60)!=W(p,0x8c60)||(W(m,0x8c60)&0xff)!=1&&n<3||W(p,0x81f0)==0xffff||W(p,0x82a4)==0){skipped++;}
      else{ Car c,e; c.load(p); s8 st=(s8)((u8)W(p,0x819c)-(u8)W(p,0x800c)); c.tick(R,st,pedal(W(p,0x8008)),W(p,0x800a)>>5&7,W(p,0x801a)&1,q,W(m,0x8100),q?0:W(p,0x81fc)>=W(p,0x8280)?3:7); e.load(m); std::string w; if(c.same(e,&w))ok[q]++; else{bad[q]++; if((getenv("ALL")||shown++<14))printf("frame %ld %s:%s\n",k,q?"qual":"race",w.c_str());} skids+=c.skid!=0; off+=c.kick!=0; } }
    memcpy(p,m,sizeof m);}
  printf("%s: race %ld right %ld wrong, qualifying %ld right %ld wrong, %ld skipped; skid ticks %ld, off-road ticks %ld\n",a[1],ok[0],bad[0],ok[1],bad[1],skipped,skids,off); }
