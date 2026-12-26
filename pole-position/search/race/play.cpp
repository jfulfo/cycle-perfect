// play REF frame INPUTS : both CPUs from MAME's memory at a frame, driven by an input list (wheel acc brk gear per tick); NOCARS=1 takes the cars out.
#include "machine.hpp"
#include "car.hpp"
static u16 r1[0x4000],r2[0x4000];
struct In{int w,a,b,g;};
static u64 bcd(u32 v){u64 r=0,m=1;for(int i=0;i<8;i++){r+=(v>>4*i&15)*m;m*=10;}return r;}
int main(int n,char**a){ std::string h=getenv("PPROMS")?getenv("PPROMS"):"roms",R=a[1]; int frame=atoi(a[2]); initTables(getenv("DAB")?getenv("DAB"):"z8000dab.h"); if(!loadRoms(h.c_str(),"poleposa2",r1,r2))return 2; bool nc=getenv("NOCARS"),v=getenv("V");
  std::vector<In> in; {FILE*f=fopen(a[3],"r"); if(!f)return 2; char l[400];while(fgets(l,400,f)){In x;int k;if(sscanf(l,"%d %d %d %d %d",&k,&x.w,&x.a,&x.b,&x.g)==5)in.push_back(x);}fclose(f);}
  for(int md=0;md<2;md++){ static Machine M; M.init(r1,r2,md); FILE*f=fopen((R+".ram").c_str(),"rb"),*g=fopen((R+".reg").c_str(),"r"); static u8 b[0x3000]; fseek(f,(long)frame*0x3000,0); if(fread(b,1,0x3000,f)!=0x3000)return 2; fclose(f); char line[1000]; for(int i=0;i<=frame;i++)if(!fgets(line,1000,g))return 2; fclose(g);
    {char*p=line;strtol(p,&p,10);strtol(p,&p,10);for(int c=0;c<2;c++){for(int i=0;i<16;i++)M.c[c].r[i]=strtol(p,&p,16);M.c[c].pc=strtol(p,&p,16);M.c[c].fcw=strtol(p,&p,16);while(*p==' '||*p=='|')p++;}}
    M.c[0].psap=M.c[1].psap=0x100; for(int i=0;i<0x1800;i++)M.sh.ram[i]=b[2*i]<<8|b[2*i+1]; auto W=[&](u16 A)->u16&{return M.sh.ram[(A-0x8000)>>1];};
    Rules RU=rulesFrom(r1); Car car; car.load(M.sh.ram); u64 sum=bcd((u32)W(0x81b8)<<16|W(0x81ba)); u32 last=(u32)W(0x81b8)<<16|W(0x81ba); u8 dial=W(0x800c); long mism=0; int k=0,st=0,lapc=W(0x81fc); W(0x82bc);
    for(k=0;k<30000;k++){ In x=k<(int)in.size()?in[k]:In{0,7,0,1}; if(nc)for(int i=0;i<7;i++)W(0x8b00+32*i)=0;
      dial=(u8)W(0x819c)-x.w; M.c[0].wb(0x800d,dial);M.c[0].wb(0x8009,x.a?0x20+x.a*16+0x0:0);M.c[0].wb(0x800b,x.b*32);M.c[0].wb(0x801b,(W(0x801a)&0xfe)|x.g);
      int s=W(0x8014); u32 S=(u32)W(0x8170)<<16|W(0x8172); M.vblank(); for(int l=0;l<264;l++)M.line();
      if(s==8&&W(0x8014)==8&&nc){ car.tick(RU,x.w,x.a,x.b,x.g,false,0,(W(0x81fc)>=W(0x8280))?3:7); Car e;e.load(M.sh.ram);std::string w;if(!car.same(e,&w)){if(mism++<5&&!md)printf("tick %d model differs:%s\n",k,w.c_str());car=e;} }
      if(W(0x81fc)!=lapc){lapc=W(0x81fc); if(!md)printf("line %d after %d ticks = %.3f s, clock %d, left %d, cars %d\n",lapc-4+0,k+1,(k+1)/40.0,W(0x81f0),W(0xa802),W(0x828a));}
      if(W(0x8014)!=st){st=W(0x8014); if(!md||W(0x8012)==4)printf("  state %d/%d tick %d y %04x left %d cars %d score %04x%04x\n",W(0x8012),st,k+1,W(0x8184),W(0xa802),W(0x828a),W(0x81b8),W(0x81ba));}
      if(W(0x8012)!=3)break; }
    printf("%s adding: final score %04x%02x.%02x, division overflow %llu, model mismatches %ld\n",md?"MAME's":"correct",W(0x81b8),W(0x81ba)>>8,W(0x81ba)&255,(unsigned long long)(M.c[0].divOver+M.c[1].divOver),mism); } }
