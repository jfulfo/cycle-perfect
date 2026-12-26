// chase MODE DIR: the drawn score figures of the chase: sprite registers as the program writes them, pixels from the sprite ROM, colours from the lookup PROM; x of the drawn pixels on the 224 pixel wide picture
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int mode; static int an(void*m,int a); static unsigned char pos[16];
#define UNMANS an
#define WRHOOK(m,a,v) do{ int q_=(a)&0x5fff; if(q_>=0x5060&&q_<0x5070) pos[q_-0x5060]=(v); }while(0)
#include "pm.h"
static int an(void*m_,int a){ return mode?0x1B:0xBF; }
static M m; static u8 sp[4096],lk[256]; static int pix(int code,int x,int y){ int bx= x<4?64+x: x<8?128+x-4: x<12?192+x-8: x-12; int by= y<8?y*8:256+(y-8)*8; int b=code*512+bx+by; int p1=sp[b>>3]>>(7-(b&7))&1; b+=4; int p0=sp[b>>3]>>(7-(b&7))&1; return p1<<1|p0; }
int main(int c,char**v){ rom_load(); mode=atoi(v[1]); char n[300]; sprintf(n,"%s/pacman.5f",v[2]); FILE*f=fopen(n,"rb"); fread(sp,1,4096,f); fclose(f); sprintf(n,"%s/82s126.4a",v[2]); f=fopen(n,"rb"); fread(lk,1,256,f); fclose(f); pm_reset(&m,0xC9); int pe=0; for(int i=0;i<1600;i++){ pm_step(&m,0,0); int e=MB(&m,0x4DA4); if(i<900) continue; if(e&&e==pe){ static int done[5]; if(!done[e]){ static int w; if(++w<4) { pe=e; continue; } w=0; done[e]=1; printf("figure %d (picture %d)\n",e,i); for(int s=1;s<7;s++){ int code=MB(&m,0x4FF0+2*s)>>2,fx=MB(&m,0x4FF0+2*s)&1,fy=MB(&m,0x4FF0+2*s)>>1&1,col=MB(&m,0x4FF1+2*s)&31,r=pos[2*s],q=pos[2*s+1]; int lo=99,hi=-1; char g[16][17]; memset(g,'.',sizeof g); for(int y=0;y<16;y++) for(int x=0;x<16;x++){ int P=pix(code,fx?15-x:x,fy?15-y:y); if(lk[col*4+P]&15){ int X=15-y; if(X<lo) lo=X; if(X>hi) hi=X; g[x][X]='#'; } } if(hi<0) continue; printf("  sprite %d code %02X colour %02X registers %d %d: drawn x %d..%d, middle %.1f%s\n",s,code,col,r,q,239-r+lo,239-r+hi,239-r+(lo+hi)/2.0,s<3?" (hardware shifts sprites 1, 2 by one pixel: minus 1)":""); if(code>=0x28&&code<0x2C) for(int x=0;x<16;x++) printf("      %.16s\n",g[x]); } } } pe=e; } }
