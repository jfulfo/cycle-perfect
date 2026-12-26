// boot / sanity: attract mode, coin, start, idle play; dumps VRAM+sprites for tools/render.py
#include "dk.h"
static void dump(M*m,const char*fn){ FILE*f=fopen(fn,"wb"); fwrite(m->vid,1,0x400,f); fwrite(m->spr,1,0x400,f); u8 p=m->palA*1+m->palB*2; fwrite(&p,1,1,f); fclose(f); }
static M m,n;
int main(int c,char**v){ rom_load(); dk_reset(&m,0x80);
  // selftest of the idle-loop fast forward
  if(c>1&&!strcmp(v[1],"selftest")){ dk_reset(&n,0x80); for(int i=0;i<8000;i++){ u8 in2= (i>=600&&i<606)?0x80:(i>=650&&i<656)?4:0; u8 in0=(i*2654435761u>>13)&31; m.in2=n.in2=in2; m.in0=n.in0=in0; dk_noskip=0; dk_frame(&m); dk_noskip=1; dk_frame(&n); u8 r=m.z.r; n.z.r=m.z.r=0; if(memcmp(&m,&n,sizeof m)){ printf("differ at frame %d\n",i); return 1;} } printf("selftest ok, lag %u badread %u\n",m.lag,dk_badread); return 0; }
  int last=-1; char fn[256];
  for(int i=0;i<4200;i++){ m.in2= (i>=1400&&i<1406)?0x80:(i>=1450&&i<1456)?4:0; m.in0= i>2700? ((i/40)&1? J_R:J_R|((i%40)<2?J_J:0)):0; dk_frame(&m); int k=(RAMB(&m,0x6005)<<8)|RAMB(&m,0x600A); if(k!=last){ printf("frame %d mode %d/%02x screen %d level %d lag %u\n",i,k>>8,k&255,RAMB(&m,0x6227),RAMB(&m,0x6229),m.lag); last=k; }
    if(i==700||i==1300||i==1445||i==2300||i==2650||i==2790||i==3000){ snprintf(fn,sizeof fn,"work/shot%d.bin",i); dump(&m,fn);} }
  printf("bad reads %u\n",dk_badread); }
