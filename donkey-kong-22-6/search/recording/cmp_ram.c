// our emulator (nothing supplied from MAME) against a MAME dump: cmp_ram INPUT TIME RAM
// RAM is dumped by mame/dump.lua at the moment the NMI handler is entered (first fetch of 0066), or at frame end if the NMI is masked.
#define WITH_SND
#include <string.h>
#include "z80.h"
static int nmc,rel; static void snap(void*);
#define NMIHOOK(m) (nmc=m->cyc,snap(m))
#include "dk.h"
static u8 S[0x1000]; static int have; static void snap(void*p){ M*m=p; memcpy(S,m->ram,0xC00); memcpy(S+0xC00,m->vid,0x400); have=1; }
static M mm,*m=&mm; static int PK[64][3],npk; static void pk_load(char*f){ FILE*p=fopen(f,"r"); while(p&&fscanf(p,"%d %d %d",&PK[npk][0],&PK[npk][1],&PK[npk][2])==3) npk++; } static void pk_do(int fr){ for(int i=0;i<npk;i++) if(PK[i][0]==fr) m->ram[PK[i][1]-0x6000]=PK[i][2]; }
int main(int c,char**v){ rom_load(); dk_reset(m,0x80); if(c>4) pk_load(v[4]); FILE*fi=fopen(v[1],"rb"),*ft=fopen(v[2],"r"),*fr=fopen(v[3],"rb"); int f,n,d1,d0; long N=0,bad=0,bn=0,first=0,frames_nmi=0; static u8 r[0x1000];
  while(fscanf(ft,"%d %d %d %d",&f,&n,&d1,&d0)==4){ int a=fgetc(fi),b=fgetc(fi); if(a==EOF) a=b=0; m->in0=a; m->in2=b; nmc=0; have=0; pk_do(N); dk_frame(m); N++; if(n!=nmc){ if(!bn) printf("NMI entry differs first in frame %ld: mame %d ours %d\n",N,n,nmc); bn++; }
    if(!n) continue; frames_nmi++; if(fread(r,1,0x1000,fr)!=0x1000){ puts("dump too short"); break; } int k=0; for(int j=0;j<0x1000;j++) if(r[j]!=S[j]){ if(k<8&&bad<4) printf("  frame %ld %04x mame %02x ours %02x\n",N,j<0xC00?0x6000+j:0x7400+j-0xC00,r[j],S[j]); k++; } if(k){ bad++; if(!first) first=N; } }
  printf("frames %ld, compared at NMI entry %ld x 4096 bytes: frames with a RAM difference %ld (first %ld), NMI times that differ %ld, lag %u\n",N,frames_nmi,bad,first,bn,m->lag); }
