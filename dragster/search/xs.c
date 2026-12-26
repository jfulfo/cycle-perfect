// Stella (libretro core 6.2.1, unmodified) driver: random Dragster races from power-on. Writes one 141-byte record per video frame to stdout.
// xs CORE ROM SEED SESSIONS [flipF=N|flipL=N|flipR=N: control; in session 0, frame N, the record gives the wrong value for one input]
// record: kind(1 = first of a power-on, 0 = later) swcha swchb inpt4 inpt5 (what was given to Stella for this frame), ram[128], A X Y SP P(N80 V40 D08 I04 Z02 C01) PCl PCh, spare
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <unistd.h>
struct gi{const char*path;const void*data;size_t size;const char*meta;};
static int J[2]; static _Bool env(unsigned cmd,void*d){ return cmd==10; } static void vid(const void*d,unsigned w,unsigned h,size_t p){} static void aud(int16_t l,int16_t r){} static size_t audb(const int16_t*d,size_t n){return n;} static void poll(void){}
static int16_t st(unsigned port,unsigned dev,unsigned idx,unsigned id){ if(port>1||(dev&255)!=1||id>15)return 0; return (J[port]>>id)&1; }
static uint64_t g; static unsigned R(void){ g^=g<<13; g^=g>>7; g^=g<<17; return (g>>11)&0x7fffffff; }
#define S(r,name,...) static r(*name)(__VA_ARGS__)
S(void,set_environment,void*);S(void,set_video_refresh,void*);S(void,set_audio_sample,void*);S(void,set_audio_sample_batch,void*);S(void,set_input_poll,void*);S(void,set_input_state,void*);S(void,init,void);S(_Bool,load_game,const struct gi*);S(void,unload_game,void);S(void,run,void);S(uint8_t*,get_memory_data,unsigned);S(size_t,serialize_size,void);S(_Bool,serialize,void*,size_t);
static uint8_t sv[200000]; static size_t sn;
int main(int c,char**v){ FILE*out=fdopen(dup(1),"wb"); freopen("/dev/null","w",stdout); static uint8_t rom[2048]; FILE*f=fopen(v[2],"rb"); fread(rom,1,2048,f); fclose(f); long seed=atol(v[3]),ses=atol(v[4]); long flip=c>5?atol(v[5]+6):-1; int fk=c>5?v[5][4]:0; /* flipF=N fire, flipL=N stick left, flipR=N Reset, all player 0 */
  void*h=dlopen(v[1],RTLD_NOW); if(!h){fputs(dlerror(),stderr);return 2;}
#define L(n) *(void**)&n=dlsym(h,"retro_" #n)
  L(set_environment);L(set_video_refresh);L(set_audio_sample);L(set_audio_sample_batch);L(set_input_poll);L(set_input_state);L(init);L(load_game);L(unload_game);L(run);L(get_memory_data);L(serialize_size);L(serialize);
  set_environment(env);init();set_video_refresh(vid);set_audio_sample(aud);set_audio_sample_batch(audb);set_input_poll(poll);set_input_state(st);
  g=seed*7919+12345678912345ull; struct gi gi={"dragster.a26",rom,2048,0};
  for(long s=0;s<ses;s++){ if(!load_game(&gi)){fprintf(stderr,"load failed\n");return 2;} sn=serialize_size(); if(sn>sizeof sv)return 3;
    int races=1+R()%2, fr=0; int sw=0x3F; int held[2]={0,0}; int swb=0, sync=0;            // difficulty/TV switches: set by one-frame presses below
    for(int k=0;k<races;k++){ int pre=2+R()%40, sel=R()%4, pol=R(), len=pol%40==0?6400:420+pol%700, bad=R()%100<15?R()%len:-1, what=R()%2; int total=pre+sel*2+1+len;
      for(int i=0;i<total;i++,fr++){ if(sync<4) i=0; int quiet=sync<4; /* no input until four synchronised frames have gone by */ uint8_t*r=get_memory_data(2); int a=0xFF,sb=0,fire[2]={0,0}; J[0]=J[1]=0;
        if(!quiet&&(sync==4||R()%300==0)){ int d=R()&7; if(d&1){J[0]|=1<<10; swb|=0x40;} else J[0]|=1<<12; if(d&2){J[0]|=1<<11; swb|=0x80;} else J[0]|=1<<13; if(d&4){J[0]|=1<<15; swb|=8;} else J[0]|=1<<14; }
        if(i<pre){ if(!quiet&&R()%8==0) fire[R()&1]=1; }
        else if(i<pre+sel*2){ if(!((i-pre)&1)) sb=2; }
        else if(i==pre+sel*2) sb=1;
        else { int t=i-pre-sel*2-1; if(t==bad) sb=what?1:2;
          for(int q=0;q<2;q++){ int u=R(),w=R(); static const int nz[5]={0,1,5,20,50}; int noise=nz[(pol/64+q)%5]; int cc=r[0x4C+q],rpm=r[0x28+q]; int lng=pol%40==0; int safe=rpm<((cc%128==0||cc>=128)?29:31);
            fire[q]=u%100<noise?w%2==0:(safe&&!lng); int cd=r[0x0D]!=0,may=!cd||pol%3==0;
            if(held[q]){ if(may&&w/2%3) held[q]=0; } else if(w/8%(cd?60:6+pol/1024%40)==0&&!lng) held[q]=1;
            int d=0; if(held[q]) d|=1<<6; else if(R()%400==0) d|=1<<7; int ud=R()%3; if(ud==1)d|=1<<4; if(ud==2)d|=1<<5; J[q]|=d; } }
        for(int q=0;q<2;q++){ if(fire[q])J[q]|=1; int n=0xF; if(J[q]>>4&1)n&=~1; if(J[q]>>5&1)n&=~2; if(J[q]>>6&1)n&=~4; if(J[q]>>7&1)n&=~8; a&=q?0xF0|n:n<<4|0xF; }
        if(sb&1)J[0]|=1<<3; if(sb&2)J[0]|=1<<2;
        uint8_t o[141]; memset(o,0,sizeof o); o[0]=fr==0; serialize(sv,sn); { int P=0; for(int z=0;z<4;z++){ if(sv[963+z]==0xFE)P|=0x10<<z; if(sv[997+z]==0xFE)P|=1<<z; } o[1]=P; } o[2]=sv[1026]; /* the switch register Stella uses in this run; a press arrives one run late */ o[3]=sv[967]==0xFE?0xBF:0x3F; o[4]=sv[1001]==0xFE?0xBF:0x3F; 
        run(); r=get_memory_data(2); memcpy(o+5,r,128);
        if(!serialize(sv,sn))return 3; o[2]=(o[2]&~0xC8)|(sv[1026]&0xC8); /* difficulty and TV switches act at the start of the same run */ if(sv[29]==0x9A&&sv[30]==0xF2) sync++; memcpy(o+133,sv+24,4); { int F=0; static const int bit[7]={128,64,0,8,4,-2,1}; for(int z=0;z<7;z++){ int t=sv[31+z]==0xFE; if(bit[z]==-2){ if(!t)F|=2; } else if(t)F|=bit[z]; } o[137]=F; } o[138]=sv[29]; o[139]=sv[30]; if(s==0&&fr==flip){ if(fk=='F')o[3]^=0x80; if(fk=='L')o[1]^=0x40; if(fk=='R')o[2]^=1; } fwrite(o,1,sizeof o,out); } }
    unload_game(); } fclose(out); }
