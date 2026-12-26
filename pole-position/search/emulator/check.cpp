// check REF [first-frame [frames]] : starts from MAME's memory and registers at one frame and compares all 12 KB after every further frame
#include "machine.hpp"
#include <map>
struct W{int f,l;u16 a;u8 v;};
int main(int n,char**a){ std::string R=a[1]; int first=n>2?atoi(a[2]):0,maxf=n>3?atoi(a[3]):1<<30; std::string roms=getenv("PPROMS")?getenv("PPROMS"):"roms";
  initTables(getenv("DAB")?getenv("DAB"):"z8000dab.h"); static u16 r1[0x4000],r2[0x4000]; if(!loadRoms(roms.c_str(),"poleposa2",r1,r2))return 2; static Machine M; M.init(r1,r2,!getenv("RIGHT"));
  FILE*f=fopen((R+".ram").c_str(),"rb"),*g=fopen((R+".reg").c_str(),"r"),*z=fopen((R+".z80").c_str(),"r"); if(!f||!g||!z){perror("ref");return 2;}
  std::vector<W> w; {W x;unsigned A,v;while(fscanf(z,"%d %d %x %x",&x.f,&x.l,&A,&v)==4){x.a=A;x.v=v;w.push_back(x);}}
  static u8 buf[0x3000]; auto rd=[&]{return fread(buf,1,0x3000,f)==0x3000;}; int fr0=0; char line[1000]; for(int i=0;i<=first;i++){if(!rd()||!fgets(line,1000,g))return 2;}
  { char*p=line; fr0=strtol(p,&p,10); strtol(p,&p,10); for(int c=0;c<2;c++){for(int i=0;i<16;i++)M.c[c].r[i]=strtol(p,&p,16); M.c[c].pc=strtol(p,&p,16);M.c[c].fcw=strtol(p,&p,16); while(*p==' '||*p=='|')p++;} }
  M.c[0].psap=M.c[1].psap=0x100;
  for(int i=0;i<0x1800;i++)M.sh.ram[i]=buf[2*i]<<8|buf[2*i+1];
  if(getenv("I1"))M.c[0].ic=atoi(getenv("I1")); if(getenv("I2"))M.c[1].ic=atoi(getenv("I2"));
  if(getenv("NOCARS"))for(int i=0;i<7;i++)M.sh.ram[(0xb00+32*i)/2]=0;
  size_t wi=0; while(wi<w.size()&&w[wi].f<first+1)wi++; std::map<int,int> badA; int badF=0,k; long st=0; 
  for(k=0;k<maxf;k++){ M.vblank(); int F=first+1+k; for(int l=0;l<264;l++){ while(wi<w.size()&&w[wi].f==F&&w[wi].l<=l){M.c[0].wb(w[wi].a,w[wi].v);wi++;} M.line(); } while(wi<w.size()&&w[wi].f==F)M.c[0].wb(w[wi].a,w[wi].v),wi++;
    if(!rd())break; int d=0; for(int i=0;i<0x1800;i++){u16 v=buf[2*i]<<8|buf[2*i+1]; int A=0x8000+2*i; if(v!=M.sh.ram[i]){ if((A>=0x86c0&&A<0x8700)||(A>=0x8ec0&&A<0x8f00)){st++;continue;} if((badF<3||getenv("PR"))&&d<12)printf("frame %d (%d): %04x mame %04x mine %04x\n",k,fr0+k+1,0x8000+2*i,v,M.sh.ram[i]); d++;badA[i]++;}} if(d)badF++;
    if(getenv("NOCARS"))for(int i=0;i<7;i++)M.sh.ram[(0xb00+32*i)/2]=0;
    if(badF>=3&&!getenv("ALL")){printf("stopped\n");break;} }
  printf("%d frames, %d with differences outside the two stacks (stack cells %ld), score mine %04x%04x, div overflow %llu %llu\n",k,badF,st,M.sh.ram[0xdc],M.sh.ram[0xdd],(unsigned long long)M.c[0].divOver,(unsigned long long)M.c[1].divOver); int c=0; for(auto&x:badA)if(c++<(getenv("LIST")?99999:40))printf("%04x:%d ",0x8000+2*x.first,x.second); puts("");}
