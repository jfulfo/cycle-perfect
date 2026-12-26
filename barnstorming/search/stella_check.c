/* Independent check: drives Stella's libretro core (built from the official source) with an input listing
   or the BizHawk log, reads the console RAM after every frame, and compares it with our emulator. */
#include <dlfcn.h>
#include "emu.h"
#include "movie.h"
uint8_t ROM[4096];
struct gi{const char*path;const void*data;size_t size;const char*meta;};
/* This Stella version replays a joystick or Reset change in the middle of the frame in which it is delivered, after the
   game has read its inputs, while difficulty switches act at once. So momentary inputs are delivered one frame early. */
static int cur,nxt;static unsigned long frames;
static _Bool env(unsigned cmd,void*d){ if(cmd==10)return 1; /* pixel format */ (void)d; return 0; }
static void vid(const void*d,unsigned w,unsigned h,size_t p){frames++;}
static void aud(int16_t l,int16_t r){} static size_t audb(const int16_t*d,size_t n){return n;} static void poll(void){}
static int16_t st(unsigned port,unsigned dev,unsigned idx,unsigned id){ if(port||dev!=1)return 0; int b=0;
  int x=nxt; if(x&IU)b|=1<<4; if(x&ID)b|=1<<5; if(x&IL)b|=1<<6; if(x&IR)b|=1<<7; if(x&IB)b|=1<<0; if(x&IRES)b|=1<<3; if(x&ISEL)b|=1<<2;
  x=cur; b|=(x&ILA)?1<<10:1<<12; b|=(x&IRA)?1<<11:1<<13; if(id==256)return b; return id<16?(b>>id)&1:0; }
static int readlist(const char*fn,int*in){FILE*f=fopen(fn,"r");char l[128];int n=0;if(!f){perror(fn);exit(1);}while(fgets(l,128,f)){if(l[0]=='#')continue;int i;char s[32]="";if(sscanf(l,"%d %31s",&i,s)<1)continue;int x=0;
  for(char*p=s;*p;p++)switch(*p){case'R':x|=IRES;break;case'S':x|=ISEL;break;case'U':x|=IU;break;case'D':x|=ID;break;case'B':x|=IB;break;case'A':x|=ILA;break;case'r':x|=IRA;break;}in[n++]=x;}fclose(f);return n;}
int main(int c,char**v){ static int in[20000];loadrom(v[2]);int n=strstr(v[3],".input")?readmovie(v[3],in,19000):readlist(v[3],in);
  void*h=dlopen(v[1],RTLD_NOW);if(!h){puts(dlerror());return 2;}
#define S(r,name,...) r(*name)(__VA_ARGS__)=dlsym(h,"retro_" #name)
  S(void,set_environment,void*);S(void,set_video_refresh,void*);S(void,set_audio_sample,void*);S(void,set_audio_sample_batch,void*);S(void,set_input_poll,void*);S(void,set_input_state,void*);
  S(void,init,void);S(_Bool,load_game,const struct gi*);S(void,run,void);S(void*,get_memory_data,unsigned);S(void,set_controller_port_device,unsigned,unsigned);
  set_environment(env);init();set_video_refresh(vid);set_audio_sample(aud);set_audio_sample_batch(audb);set_input_poll(poll);set_input_state(st);
  struct gi g={"barnstorming.a26",ROM,4096,0};if(!load_game(&g)){puts("load failed");return 2;}
  int off=c>4?atoi(v[4]):0; M m;power(&m);
  static uint8_t E[20000][128];int N=n+120;for(int i=0;i<N;i++){memcpy(E[i],m.ram,128);frame(&m,i<n?in[i]:in[n-1]&(ILA|IRA));}
  static const uint8_t W[]={0x8F,0xD5,0xD6,0xD7,0xD8,0xD9,0xDA,0xE8,0xDF,0xF3,0xA4,0xAC,0xAA,0xAB,0xD2,0xD3,0xB0,0xB5,0xB6,0xB7,0xB8,0xD0,0xA5,0xE9,0xEA,0xEB,0x90,0x91};
  int left=0x10,agree=0,bad=0,fin=-1; 
  for(int i=0;i<N;i++){int k=i-off;cur=k<0?0:k<n?in[k]:in[n-1]&(ILA|IRA);nxt=k+1<0?0:k+1<n?in[k+1]:0;run();uint8_t*r=get_memory_data(2);
#define Q(a) r[(a)-0x80]
    if(k<0)continue; if(k+1<N){int d=0;for(unsigned j=0;j<sizeof W;j++)if(r[W[j]-0x80]!=E[k+1][W[j]-0x80])d++;if(d){if(bad<4&&c>5)printf("  frame %d: %d watched bytes differ\n",k,d);bad++;}else agree++;}
    if(k>1&&Q(0xD3)!=left){left=Q(0xD3);printf("  Stella: movie frame %d barns left %02X y %d time %X:%02X.%02X\n",k,left,Q(0x8F),Q(0xB5)&15,Q(0xB6),Q(0xB7));}
    if(k>1&&(Q(0xB0)&0x80)){fin=k;printf("Stella: FINISHED at movie frame %d, movie length %d, in-game time %X:%02X.%02X\n",k,n,Q(0xB5)&15,Q(0xB6),Q(0xB7));break;}}
  if(fin<0)puts("Stella: did not finish");
  printf("frames whose watched RAM matches our emulator: %d, not matching: %d\n",agree,bad);return fin<0;}
