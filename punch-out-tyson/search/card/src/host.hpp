// Common parts of the host programs.
#pragma once
#include "../../../../punch-out/search/src/canon.hpp"
#include "../../../../punch-out/search/src/boot.hpp"
#include "decode.hpp"
#include "gpu.hpp"
struct Item { u32 st,in; u64 lk; }; struct Cst { u16 key[256]; Pad pad[32]; u32 tmpl[512]; u64 masks; }; struct Res { u64 h; u32 used,eights,flags,ins; };
static int INC; static void setclock(u8*r,int t){ long h=(long)t*INC; int fr=h&255; h>>=8; int sec=h/100; r[0x307]=fr; r[0x306]=h%100; r[0x305]=sec%10; r[0x304]=sec%60/10; r[0x302]=sec/60; r[0x311]=0xC0-sec; }
static u64 hk(const u8*k,int n){ u64 h=0x9E3779B97F4A7C15ull; for(int i=0;i<n;i+=8){ u64 w=0; memcpy(&w,k+i,n-i<8?n-i:8); h^=w; h*=0xff51afd7ed558ccdull; h^=h>>32; } h*=0xc4ceb9fe1a85ec53ull; h^=h>>29; return h?h:1; }
static void fillc(Cst&c,const u8*tmpl){ memset(&c,0,sizeof c); for(int i=0;i<KN;i++) c.key[i]=KEY[i]; for(int i=0;i<NINT;i++) c.pad[i]={INT[i].d2,INT[i].d3,INT[i].a,INT[i].b,INT[i].start}; memcpy(c.tmpl,tmpl,2048); }
static std::string ksrc(){ char d[300]; sprintf(d,"#define KN %d\n#define W %d\n#define CANONM %d\n",KN,(KN+8)/8,CANON); return std::string(d)+slurp("src/core.h")+slurp("src/kernels.cu"); }
// memory of the published run after picture PIC
static void picture(const char*fn,long pic,u8*z){ FILE*g=fopen(fn,"rb"); if(!g){ printf("no %s\n",fn); exit(1); } fseek(g,2050L*(pic-1),SEEK_SET); if(fread(z,1,2050,g)!=2050) exit(1); fclose(g); }
