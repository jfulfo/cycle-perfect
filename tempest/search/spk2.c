// spk WAVE FRAMES SEED: BY HAND ($46 set, lives, waiting enemies and score kept up by hand), then a life is lost and the game itself loads the values of that wave. Random play. Which heights appear?
#include "core.h"
#include "load.h"
#define R(a) s.ram[a]
static u64 rs; static long hs[256],hd,rst; static u32 rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs>>16; }
int main(int ac,char**av){ load_all(getenv("ROMDIR")?getenv("ROMDIR"):"local"); int w=atoi(av[1]); long F=atol(av[2]); rs=atoi(av[3])*7919u+w*104729u+77; int nm; u8*m=load_movie("w32start.txt",&nm); static S s,b; power_on(&s); for(int i=0;i<nm;i++){ s.in_b=m[2*i]; s.in_k=m[2*i+1]; run(&s); }
 for(int i=0;i<60;i++){ s.in_b=0; run(&s); }
 R(0x46)=w-1; s.ram[0x48]=6; int died=0; long f=0; for(;f<20000;f++){ s.in_b=0; run(&s); if(R(0x201)>=0x80||R(0)!=4) died=1; else if(died) break; }
 int sp=(R(0x168)<<8|R(0x163))-0x10000; printf("wave %d: after the lost life $46=%02X $9F=%02X spd %04X (%.3f per game frame) min/max types",w,R(0x46),R(0x9f),sp&0xffff,sp/256.0); for(int a=0x129;a<0x133;a++) printf(" %02X",R(a)); printf(" open %02X\n",R(0x111));
 static long yv[256],en[65536],kill[256],chip[256]; int oy[7]={0},ol[7]={0},of[7]={0}; int sph[16]; long nen=0; u8 pb[7]={0}; int hold=0,dir=0; b=s;
 long theo[256]={0}; long moves=0,odd=0;
 for(int l=0;l<16;l++) sph[l]=R(0x3ac+l);
 for(f=0;f<F;f++){ if(hold--<=0){ hold=rnd()%30; dir=(int)(rnd()%15)-7; } s.in_k=(s.in_k-dir)&15; s.in_b=(rnd()%3)?4:0; int g0=R(0x53); run(&s); hs[R(0)]++; if(R(0x201)>=0x80) hd++; if(s.dead||R(0)==5||R(1)||R(0x455)!=3||R(0x46)!=w-1){ s=b; rst++; memset(oy,0,sizeof oy); for(int l=0;l<16;l++) sph[l]=R(0x3ac+l); continue; }
  if(R(0)==4){ R(0x48)=6; if(R(0x3ab)<8) R(0x3ab)=16; R(0x42)=0x17; R(0x41)=0x20; } if(!((s.pc>=0xc7a7&&s.pc<=0xc7ac)||R(0x53)>=3)) continue;
  int here[16]={0};
  for(int i=0;i<7;i++){ int y=R(0x2df+i),t=R(0x283+i)&7,l=R(0x2b9+i)&15,out=R(0x28a+i)&0x80,fr=R(0x29f+i); int in=y&&t==3&&!out&&R(0x201)<0x80&&R(0)==4; if(in){ here[l]=1; int p=y<<8|fr; if(!oy[i]||ol[i]!=l){ if(y>=0xe0){ en[p]++; nen++; } } else if(p!=oy[i]){ moves++; int d=oy[i]-p; if(d%(-sp)) odd++; } yv[y]++; oy[i]=p; ol[i]=l; } else { if(oy[i]&&!y){ kill[R(0x3ac+ol[i])]++; } oy[i]=0; } }
  for(int l=0;l<16;l++){ int h=R(0x3ac+l); if(h!=sph[l]&&!here[l]&&h>sph[l]&&sph[l]) chip[h]++; sph[l]=h; } }
 // from the speed alone, fractions as seen at the entry
 int fmin=255,fmax=0; long f0=0; for(int p=0;p<65536;p++) if(en[p]&&(p>>8)==0xf0){ f0+=en[p]; for(int q=p;q>=0x2000;q+=sp) theo[q>>8]++; }
 long tf[256]={0}; for(int fr=0;fr<256;fr++) for(int q=0xf000|fr;q>=0x2000;q+=sp) tf[q>>8]++;
 int nf=0; for(int p=0xf000;p<0xf100;p++) nf+=en[p]!=0; int a=0,c=0,d=0,e=0,x=0; for(int h=0x20;h<0xf0;h++){ a+=yv[h]>0; c+=theo[h]>0; e+=tf[h]>0; d+=kill[h]>0; x+=yv[h]&&!tf[h]; }
 printf(" spikers entering %ld, first seen at F0 %ld, different fractions %d; moves %ld, not a multiple of the speed %ld\n heights 20-EF: seen under a spiker %d, from speed and seen fractions %d, from speed and any fraction %d, seen but not possible by that %d; left by a kill %d\n",nen,f0,nf,moves,odd,a,c,e,x,d);
 printf(" states:"); for(int i=0;i<256;i++) if(hs[i]>F/1000) printf(" %02X:%ld",i,hs[i]); printf(" dying %ld restarts %ld\n",hd,rst); printf(" ENTRY other:"); int k=0; for(int p=0;p<65536&&k<12;p++) if(en[p]&&(p>>8)!=0xf0){ printf(" %04X:%ld",p,en[p]); k++; } printf("\n SPIKER"); for(int h=0x1e;h<0xf2;h++) if(tf[h]) printf(" %02X",h); printf("\n SEEN"); for(int h=1;h<256;h++) if(yv[h]) printf(" %02X",h); printf("\n FRAC"); { static u8 fs[256]; for(int p=0;p<65536;p++) if(en[p]){ int q=p; while(q<0xf000) q-=sp; if(q<0xf100) fs[q&255]=1; } for(int i=0;i<256;i++) if(fs[i]) printf(" %02X",i); } printf("\n KILL"); for(int h=1;h<256;h++) if(kill[h]) printf(" %02X",h); printf("\n CHIP"); for(int h=1;h<256;h++) if(chip[h]) printf(" %02X:%ld",h,chip[h]); printf("\n"); }
