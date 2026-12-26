// inclk MOVIE DIP: at which clock of the picture (0 = rise of VBLANK, 50,688 clocks) the program reads the two input ports
#include <stdio.h>
#include <stdlib.h>
struct Mx; static void hk(void*m,int a);
#define RDHOOK(m,a) hk(m,a)
#include "pm.h"
static int lo[2]={99999,99999},hi[2]={-1,-1}; static long n[2],late[2],tot; static u8 mv[8000000]; static M m; static int act;
static void hk(void*q,int a){ M*z=q; if(!act||(a&0x7fff)<0x5000||(a&0x7000)!=0x5000) return; int r=(a&0xC0)>>6; if(r>1) return; int c=z->cyc; if(c<lo[r]) lo[r]=c; if(c>hi[r]) hi[r]=c; n[r]++; if(c>20000) late[r]++; }
int main(int c,char**v){ rom_load(); FILE*f=fopen(v[1],"rb"); int k=fread(mv,1,sizeof mv,f)/2; pm_reset(&m,strtol(v[2],0,16)); for(int i=0;i<k;i++){ act=i>600; pm_step(&m,mv[2*i],mv[2*i+1]); } for(int r=0;r<2;r++) printf("IN%d: %ld reads, instruction start at clock %d to %d of the picture, after 20,000: %ld\n",r,n[r],lo[r],hi[r],late[r]); int st=0,mx=0,prev=0,ch=0,both=0; for(int i=0;i<k;i++){ if(mv[2*i]!=prev) ch++; prev=mv[2*i]; int d=mv[2*i]&15; if(d&(d-1)) both++; } printf("%d pictures, stick changes %d, pictures with two directions at once %d\n",k,ch,both); }
