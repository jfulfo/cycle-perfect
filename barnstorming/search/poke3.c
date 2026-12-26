/* Three-way one-frame test: the same state is put into Stella's RAM and into our emulator, both draw one frame, and the building latch is
   compared with each other and with the collision table. */
#include <dlfcn.h>
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
struct gi{const char*path;const void*data;size_t size;const char*meta;}; static int cur,nxt;
static _Bool env(unsigned cmd,void*d){return cmd==10;} static void vid(const void*d,unsigned w,unsigned h,size_t p){} static void aud(int16_t l,int16_t r){} static size_t audb(const int16_t*d,size_t n){return n;} static void poll(void){}
static int16_t st(unsigned port,unsigned dev,unsigned idx,unsigned id){ if(port||dev!=1)return 0; int b=0,x=nxt; if(x&IU)b|=1<<4; if(x&ID)b|=1<<5; if(x&IB)b|=1; if(x&IRES)b|=1<<3; x=cur; b|=(x&ILA)?1<<10:1<<12; b|=(x&IRA)?1<<11:1<<13; if(id==256)return b; return id<16?(b>>id)&1:0; }
static uint8_t*r; static uint64_t rs=88172645463325252ull;static uint32_t rn(uint32_t n){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (rs>>20)%n;}
static void put(uint8_t*r,S s,int f){
#define P(a,x) r[(a)-0x80]=(x)
 P(0x81,f);P(0x8F,s.y);P(0xD5,s.vy);P(0xD6,s.vx);P(0xD7,s.dy);P(0xD8,s.dx);P(0xD9,s.fy);P(0xDA,s.fx);P(0xE8,s.x0);P(0xDF,s.xb);P(0xF3,s.type);P(0xA4,s.idx);P(0xAA,s.kst);P(0xAB,s.fallT);P(0xD2,s.cd);P(0xD3,s.left);P(0xB0,0);P(0xCF,1);P(0xD0,s.gf);P(0xA5,s.gi);P(0xDC,s.dc);P(0xF1,s.f1);P(0xF2,s.f2);P(0x90,s.pa);P(0x91,s.wa);P(0xD1,0);P(0xA8,0);P(0xD4,0);
 P(0xB5,0);P(0xB6,1);P(0xB7,1);P(0xB8,0);P(0xF4,(s.type?s.xb<24:ROM[0xC00+s.idx]==0)?0:0xFF); for(int k=0;k<4;k++){P(0xB1+k,s.hit[k]?0x80:0);P(0xAC+k,s.tmr[k]);} for(int k=1;k<4;k++){P(0xE8+k,s.gx[k]);P(0xE0+k,s.gc[k]);P(0xC2+k,s.gn[k]);P(0xC5+k,s.gt[k]);P(0xED+k,s.ga[k]);} }
int main(int c,char**v){ loadrom(v[1]);tables(v[2]); int reps=atoi(v[4]); void*h=dlopen(v[3],RTLD_NOW); if(!h){puts(dlerror());return 2;}
#define SY(rt,name,...) rt(*name)(__VA_ARGS__)=dlsym(h,"retro_" #name)
 SY(void,set_environment,void*);SY(void,set_video_refresh,void*);SY(void,set_audio_sample,void*);SY(void,set_audio_sample_batch,void*);SY(void,set_input_poll,void*);SY(void,set_input_state,void*);SY(void,init,void);SY(_Bool,load_game,const struct gi*);SY(void,run,void);SY(void*,get_memory_data,unsigned);
 set_environment(env);init();set_video_refresh(vid);set_audio_sample(aud);set_audio_sample_batch(audb);set_input_poll(poll);set_input_state(st); struct gi g={"barnstorming.a26",ROM,4096,0}; if(!load_game(&g))return 2;
 for(int i=0;i<30;i++)run(); nxt=IRES;run();nxt=IB;run();nxt=IB;run();run(); r=get_memory_data(2);
 M m0; power(&m0); frame(&m0,0);frame(&m0,IRES);frame(&m0,IB);frame(&m0,IB);
 for(int barn=0;barn<2;barn++){ long n=0,se=0,et=0,st_=0,sk=0; int shown=0;
 for(int x=0;x<(barn?184:160);x++)for(int y=20;y<=125;y++)for(int pa=0;pa<3;pa++)for(int wa=0;wa<(barn?1:3);wa++)for(int rep=0;rep<reps;rep++){
   S s; m_init(&s); s.on=1; s.left=5; s.kst=0xFF; do s.f=rn(256)|1;while(0); s.y=y; s.pa=pa; s.wa=barn?rn(3):wa; s.cd=40; s.fallT=30; s.vx=0; s.fx=0; s.dx=1;
   do s.idx=1+rn(63);while(ROM[0xC00+s.idx]!=(barn?2:3)); s.type=barn; if(barn){s.xb=x;s.x0=(x-0x18)&255;if(s.x0>=0xE0)s.x0-=0x60;}else s.x0=x;
   s.dc=rn(8);s.f1=ROM[0xEBA+s.dc];s.f2=0;
   nxt=cur=0; run(); put(r,s,s.f-1); M m=m0; memcpy(m.ram,r,128); m.ram[1]=s.f;
   run(); frame(&m,0); int a=r[0x31]>>7,b=R(&m,0xB1)>>7,x2=R(&m,barn?0xDF:0xE8),y2=R(&m,0x8F),pa2=R(&m,0x90),wa2=R(&m,0x91);
   if(x2!=r[barn?0x5F:0x68]||y2!=r[0xF]||pa2!=r[0x10]||wa2!=r[0x11]||x2!=x||y2!=y){sk++;continue;}
   int t=barn?TB[y2-20][x2][pa2]:TW[y2-20][x2][pa2][wa2]; n++; se+=a!=b; et+=b!=t; if(a!=t){st_++; if(shown++<8)printf("  x %d y %d pa %d wa %d building %d: Stella %d, emulator %d, table %d\n",x2,y2,pa2,wa2,s.idx,a,b,t);} }
 printf("%s: %ld one-frame states; Stella/emulator differ %ld, emulator/table differ %ld, Stella/table differ %ld; %ld skipped\n",barn?"barn":"windmill",n,se,et,st_,sk);fflush(stdout);} }
