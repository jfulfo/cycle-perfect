/* Is the contact table right about geese, and about everything in ordinary play, according to an independent picture chip (Stella)?
   poke4 ROM TABLES STELLA.so geese REPS       every goose entry: one frame in Stella and in our emulator, the three lanes at different places, random surroundings
   poke4 ROM TABLES STELLA.so play SEED GAMES  random play in Stella, in our emulator and in the per-frame model at once; all contact flags and game variables */
#include <dlfcn.h>
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
struct gi{const char*path;const void*data;size_t size;const char*meta;}; static int cur,nxt;
static _Bool env(unsigned cmd,void*d){return cmd==10;} static void vid(const void*d,unsigned w,unsigned h,size_t p){} static void aud(int16_t l,int16_t r){} static size_t audb(const int16_t*d,size_t n){return n;} static void poll(void){}
static int16_t st(unsigned port,unsigned dev,unsigned idx,unsigned id){ if(port||dev!=1)return 0; int b=0,x=nxt; if(x&IU)b|=1<<4; if(x&ID)b|=1<<5; if(x&IL)b|=1<<6; if(x&IR)b|=1<<7; if(x&IB)b|=1; if(x&IRES)b|=1<<3; x=cur; b|=(x&ILA)?1<<10:1<<12; b|=(x&IRA)?1<<11:1<<13; if(id==256)return b; return id<16?(b>>id)&1:0; }
static uint8_t*r; static uint64_t rs=88172645463325252ull;static uint32_t rn(uint32_t n){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (rs>>20)%n;}
static void put(uint8_t*r,S s,int f){
#define P(a,x) r[(a)-0x80]=(x)
 P(0x81,f);P(0x8F,s.y);P(0xD5,s.vy);P(0xD6,s.vx);P(0xD7,s.dy);P(0xD8,s.dx);P(0xD9,s.fy);P(0xDA,s.fx);P(0xE8,s.x0);P(0xDF,s.xb);P(0xF3,s.type);P(0xA4,s.idx);P(0xAA,s.kst);P(0xAB,s.fallT);P(0xD2,s.cd);P(0xD3,s.left);P(0xB0,0);P(0xCF,1);P(0xD0,s.gf);P(0xA5,s.gi);P(0xDC,s.dc);P(0xF1,s.f1);P(0xF2,s.f2);P(0x90,s.pa);P(0x91,s.wa);P(0xD1,0);P(0xA8,0);P(0xD4,0);
 P(0xB5,0);P(0xB6,1);P(0xB7,1);P(0xB8,0);P(0xF4,(s.type?s.xb<24:ROM[0xC00+s.idx]==0)?0:0xFF); for(int k=0;k<4;k++){P(0xB1+k,s.hit[k]?0x80:0);P(0xAC+k,s.tmr[k]);} for(int k=1;k<4;k++){P(0xE8+k,s.gx[k]);P(0xE0+k,s.gc[k]);P(0xC2+k,s.gn[k]);P(0xC5+k,s.gt[k]);P(0xED+k,s.ga[k]);} }
int main(int c,char**v){ loadrom(v[1]);tables(v[2]); void*h=dlopen(v[3],RTLD_NOW); if(!h){puts(dlerror());return 2;}
#define SY(rt,name,...) rt(*name)(__VA_ARGS__)=dlsym(h,"retro_" #name)
 SY(void,set_environment,void*);SY(void,set_video_refresh,void*);SY(void,set_audio_sample,void*);SY(void,set_audio_sample_batch,void*);SY(void,set_input_poll,void*);SY(void,set_input_state,void*);SY(void,init,void);SY(_Bool,load_game,const struct gi*);SY(void,run,void);SY(void*,get_memory_data,unsigned);
 set_environment(env);init();set_video_refresh(vid);set_audio_sample(aud);set_audio_sample_batch(audb);set_input_poll(poll);set_input_state(st); struct gi g={"barnstorming.a26",ROM,4096,0}; if(!load_game(&g))return 2;
 for(int i=0;i<30;i++)run(); nxt=IRES;run();nxt=IB;run();nxt=IB;run();run(); r=get_memory_data(2);
 M m0; power(&m0); frame(&m0,0);frame(&m0,IRES);frame(&m0,IB);frame(&m0,IB);
 if(!strcmp(v[4],"geese")){ int reps=atoi(v[5]); long n=0,se=0,st_=0,et=0,sk=0,hit=0,b0=0; int shown=0;
  static uint8_t seen[3][106][162][2][3][3]; long lo=0;
  for(int rep=0;rep<reps;rep++)for(int x=0;x<162;x++)for(int y=20;y<=125;y++)for(int pa=0;pa<3;pa++)for(int ga=0;ga<3;ga++)for(int two=0;two<2;two++){
   S s; m_init(&s); s.on=1; s.left=5; s.kst=0xFF; s.f=rn(256)|1; s.y=y; s.pa=pa; s.wa=rn(3); s.cd=40; s.fallT=30; s.vx=0; s.fx=0; s.dx=1; s.dc=rn(8); s.f1=ga<<4; s.f2=0; s.gf=0; s.gi=rn(16);
   s.idx=1+rn(63); int k0=ROM[0xC00+s.idx]; s.type=k0==2; if(s.type){s.xb=rn(184);s.x0=(s.xb-0x18)&255;if(s.x0>=0xE0)s.x0-=0x60;}else s.x0=rn(160);
   int gx[4]={0,x,(x*35+11+rep*13)%162,(x*125+5+rep*29)%162}; for(int k=1;k<4;k++){s.gx[k]=gx[k];s.gc[k]=(two^(k&1&rep))?4:0;s.gt[k]=s.gc[k]?4:0;s.gn[k]=rn(4);s.ga[k]=ga<<4;}
   nxt=cur=0; run(); put(r,s,s.f-1); M m=m0; memcpy(m.ram,r,128); m.ram[1]=s.f; run(); frame(&m,0);
   if(r[0xF]!=y||r[0x10]!=pa){sk++;continue;}
   int a0=r[0x31]>>7,e0=R(&m,0xB1)>>7; b0+=a0!=e0;
   for(int k=1;k<4;k++){ if(r[0x68+k]!=gx[k]||(r[0x60+k]&15)!=s.gc[k]||r[0x6D+k]!=ga<<4){sk++;continue;}
    int a=r[0x31+k]>>7,b=R(&m,0xB1+k)>>7,t=TG[k-1][y-20][gx[k]][s.gc[k]?1:0][ga][pa]; n++; hit+=t; se+=a!=b; et+=b!=t; seen[k-1][y-20][gx[k]][s.gc[k]?1:0][ga][pa]=1;
    if(a!=t){st_++; if(shown++<20)printf("  lane %d x %d y %d two %d ga %d pa %d: Stella %d, emulator %d, table %d\n",k,gx[k],y,s.gc[k]?1:0,ga,pa,a,b,t);} } }
  for(size_t i=0;i<sizeof seen;i++)lo+=((uint8_t*)seen)[i];
  printf("geese: %ld lane pictures (%ld with contact), %ld of %zu table entries; Stella/emulator differ %ld, emulator/table differ %ld, Stella/table differ %ld; %ld skipped; building flag Stella/emulator differ %ld\n",n,hit,lo,sizeof seen,se,et,st_,sk,b0); return st_||et||b0; }
 rs=strtoull(v[5],0,10)*0x9E3779B97F4A7C15ull+1; long fr=0,sc=0,kn=0,wk=0,mk=0,gh=0,cn=0,cg=0,fin=0; int G=atoi(v[6]);
 for(int gm=0;gm<G;gm++){
  nxt=cur=0;run(); nxt=IRES;run(); nxt=0;run(); run(); int in=0; M m=m0; memcpy(m.ram,r,128); S s; m_init(&s); /* Stella's frame ends just before the frame counter goes up */ m.ram[1]=s.f=r[1]+1;s.pa=r[0x10];s.wa=r[0x11];s.dc=r[0x5C];s.f1=r[0x71];s.f2=r[0x72]; s.y=r[0xF];
  int mode=rn(6),js=0,bt=1,la=0,ra=rn(2),tgt=60,n=600+rn(3000);
  for(int i=0;i<n;i++){ if(!rn(60))ra^=1;
   if(mode==0){if(!rn(1+rn(12)))js=rn(3);if(!rn(30))bt=rn(2);if(!rn(30))la^=1;}
   else if(mode==1){ /* after geese */ if(!rn(40))tgt=20+rn(50); bt=rn(20)>0; js=s.y>tgt?1:s.y<tgt?2:0; la=!rn(9); if(!s.type&&s.x0<60&&s.x0>5)tgt=40; }
   else if(mode==2){ /* into windmills and barns */ if(!rn(50))tgt=s.type?95+rn(31):56+rn(70); bt=rn(6)>0; js=s.y>tgt?1:s.y<tgt?2:0; la=!rn(3);}
   else {tgt=s.type?(s.xb>170?60:100+(gm%18)):(s.x0>20?50:90); js=s.y>tgt?1:s.y<tgt?2:0; bt=s.xb>70||!rn(3)||!s.type; la=s.cd>=79||!rn(50);}
   /* Stella hands the joystick over one frame later than the switches */ int nx=js|(i==0||bt?IB:0)|(la?ILA:0)|(ra?IRA:0); S o=s; cur=in; nxt=nx; run(); frame(&m,in); m_frame(&s,in); fr++; int was=in; in=nx;
   int d=0; static const uint8_t W[]={0x81,0x8F,0xD5,0xD6,0xD7,0xD8,0xD9,0xDA,0xE8,0xDF,0xF3,0xA4,0xAC,0xAD,0xAE,0xAF,0xAA,0xAB,0xD2,0xD3,0xB0,0xD0,0xA5,0xE9,0xEA,0xEB,0xE1,0xE2,0xE3,0xB1,0xB2,0xB3,0xB4,0x90,0x91,0xEE,0xEF,0xF0};
   for(unsigned j=0;j<sizeof W;j++){int a=r[W[j]-0x80],b=R(&m,W[j]); if(W[j]==0x81)a=(a+1)&255; if(W[j]>=0xB1&&W[j]<=0xB4)a>>=7,b>>=7; if(W[j]>=0xE1&&W[j]<=0xE3)a&=15,b&=15; if(a!=b){printf("DIFFER game %d frame %d cell %02X: Stella %02X, emulator %02X; y %d x0 %d xb %d type %d idx %d in %X\n",gm,i,W[j],a,b,s.y,s.x0,s.xb,s.type,s.idx,was);d=1;}}
   if(m_cmp(&s,&m,0)){printf("MODEL DIFFERS game %d frame %d\n",gm,i);m_cmp(&s,&m,1);d=1;} if(d)return 1;
   if(s.hit[0]>o.hit[0])cn++; for(int k=1;k<4;k++){if(s.hit[k]>o.hit[k])cg++;if(s.tmr[k]>o.tmr[k])gh++;} if(s.left!=o.left)sc++; if(s.tmr[0]>o.tmr[0]){kn++;if(s.kst==2)wk++;if(ROM[0xC00+s.idx]&1)mk++;} if(s.fin){fin++;break;} } }
 printf("play: %d games, %ld frames equal in Stella, emulator and model (contact flags included): %ld building contacts, %ld goose contacts, %ld barns, %ld knocks (%ld backward, %ld at windmills), %ld goose hits, %ld finished\n",G,fr,cn,cg,sc,kn,wk,mk,gh,fin); return 0; }
