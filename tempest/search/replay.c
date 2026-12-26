// replay MOVIE [stopframe rawfile] [-spk frame bytes...]: prints frame, checksums (same formula as hashall.lua)
#include <stdint.h>
struct S_; static void frame_hook(void*);
#define ON_FRAME(s) frame_hook(s)
#include "core.h"
#include "load.h"
#include <time.h>
static FILE*out; static int rawat=-1; static const char*rawfn; static int fp=-1; static u8 spk[16]; static int quiet;
static u64 h(const u8*p,int n){ u64 a=0,w; for(int i=0;i<n;i+=8){ memcpy(&w,p+i,8); a=a*0x100000001b3ull+w; } return a; }
static void frame_hook(void*v){ S*s=v; int f=s->frame+1; if(out) fprintf(out,"%d %016llx %016llx\n",f,(unsigned long long)h(s->ram,0x800),(unsigned long long)h(s->vram,0x1000));
 if(f==rawat){ FILE*o=fopen(rawfn,"wb"); fwrite(s->ram,1,0x800,o); fwrite(s->vram,1,0x1000,o); fclose(o); }
 if(f==fp) memcpy(s->ram+0x3ac,spk,16); }
int main(int ac,char**av){ const char*rd_=getenv("ROMDIR"); load_all(rd_?rd_:"local"); int n; u8*m=load_movie(av[1],&n); out=getenv("OUT")?fopen(getenv("OUT"),"w"):0;
 if(getenv("RAWAT")){ rawat=atoi(getenv("RAWAT")); rawfn=getenv("RAW"); }
 if(getenv("FP")){ fp=atoi(getenv("FP")); char*p=getenv("SP"); for(int i=0;i<16;i++) spk[i]=strtol(p,&p,16); }
 static S s; power_on(&s); struct timespec a,b; clock_gettime(CLOCK_MONOTONIC,&a); int i;
 for(i=0;i<n&&!s.dead;i++){ s.in_b=m[2*i]; s.in_k=m[2*i+1]; run(&s); }
 clock_gettime(CLOCK_MONOTONIC,&b); double t=(b.tv_sec-a.tv_sec)+(b.tv_nsec-a.tv_nsec)*1e-9;
 fprintf(stderr,"frames %d dead %d pc %04X score %02X%02X%02X wave %d lives %d flag %02X  %.2f s  %.0f fps\n",i,s.dead,s.pc,s.ram[0x42],s.ram[0x41],s.ram[0x40],s.ram[0x46]+1,s.ram[0x48],s.ram[0x455],t,i/t); }
