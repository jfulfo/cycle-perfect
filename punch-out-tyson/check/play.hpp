#pragma once
#include "em.hpp"
#include <random>
#include <string>
#include <functional>
typedef std::mt19937 G;
inline Nes bellstate(int frames=1740){ std::vector<u8> in; FILE*f=fopen("local/in1.bin","rb"); int ch; while((ch=fgetc(f))!=EOF)in.push_back(ch); fclose(f);
 static Nes n; n.power(); for(int i=0;i<frames;i++) n.runframe(i<(int)in.size()?in[i]:0); n.nmipend=false; n.fast=true; return n; }
// button chooser. style 0 random, 1 sensible, 2 sensible+aggressive, 3 passive
struct Pilot{ int style; u8 b=0; int hold=0; int alt=0;
 u8 next(const Nes&n,G&g){ const u8*r=n.ram; 
  if(r[5]||r[0xcf]){ // count: mash A,B every picture
    alt=(alt+1)&3; return alt&2?0x80:0x40; }
  if(hold>0){hold--;return b;}
  u8 T=r[0x90]&0x7f; bool att=(T>=0x15&&T<=0x18)||(T>=0x1a&&T<=0x1d); int q=g()%100;
  static const u8 pun[]={0x80,0x40,0x88,0x48}; static const u8 dod[]={1,2,1,2,4};
  if(style==0){ static const u8 bt[]={0,0x80,0x40,0x88,0x48,4,2,1,0x10,0x80,0x40,8,0}; b=bt[g()%13]; hold=1+g()%10; return b; }
  if(style==3){ b=q<70?0:(q<85?4:pun[g()%4]); hold=1+g()%8; return b; }
  if(style>=4){ static const u8 pu[]={0x80,0x40,0x88,0x48}; u8 act=r[0x50]&0x7f;
    if(r[0x4a]&&r[0x4a]>0){ if(act==1||act==2){ if(b&0xc0){ if(r[0xd5]&1||r[0xd7]&1) b= (r[0xd5]>=0x80||r[0xd7]>=0x80)?b:0; return b; } b=pu[(style==5&&g()%8)?g()%2:g()%4]; return b; } if(act>=3&&act<=6){ if(b==8) return b; b= (r[0xd2]==0&&r[0xd3]==0)?8:0; return b; } if(b&0xc0&&r[0x50]>=0x80) return b; b=0; return 0; }
    if(att&&act==1){ if(b&15){ return b; } b=0; u8 q3=r[0x93],q2=r[0x92]; bool now= (T==0x17||T==0x1d)? (q3>=0x23&&q3<=0x25&&q2<=3) : (q3>=0x18&&q3<=0x1f&&q2<=4); if(now&&g()%3==0) b=dod[g()%4]; return b; }
    if(b&15){ if(act==1&&!att) b=0; else if(act!=1&&g()%6==0) b=0; return b; }
    if(b){b=0;hold=2;return 0;} if(q<(style==5?1:3)){b=pu[g()%4];hold=2;} return b; }
  if(r[0x4a]){ if(b&0xd0){b=0;hold=0;return 0;} b= (r[0x342]&&q<25)?0x10:pun[g()%4]; hold=1+g()%3; return b; }
  if(att&&(r[0x50]&0x7f)==1){ if(b){b=0;return 0;} if(q<(style==2?25:12)){ b=dod[g()%5]; hold=2+g()%14; } else b=0; return b; }
  if(b){b=0;hold=g()%4;return 0;}
  if(q<(style==2?12:5)){ b=pun[g()%4]; hold=2; } else if(q<8+ (style==2?6:0)){ b=dod[g()%5]; hold=1+g()%5; } 
  return b; } };
// Actor: plays; with skill>0 it tries several futures at the start of an attack and keeps the best one
struct Actor{ Pilot p; G h; int left=0; int skill=0; Actor(u32 s,int st,int sk):h(s),skill(sk){p.style=st;}
 static int val(const Nes&n,int m0,int t0,int f0){ return (t0-n.ram[0x398])*4+(n.ram[0x3d1]-f0)*500-(m0-n.ram[0x391])/4; }
 bool plan(Nes&n){ const u8*r=n.ram; u8 T=r[0x90]&0x7f; bool att=(T>=0x15&&T<=0x18)||(T>=0x1a&&T<=0x1d);
  if(skill&&left<=0&&!r[5]&&!r[0xcf]&&r[0]==1&&(att||r[0x4a])&&(r[0x50]&0x7f)<=2){ int best=-9999; G bh=h; for(int k=0;k<skill;k++){ G t(h()); G t0=t; Nes c=n; Pilot q=p; for(int i=0;i<110;i++){ c.luck=t()|1; if(!c.ff(q.next(c,t))) break; } int v=val(c,r[0x391],r[0x398],r[0x3d1]); if(v>best){best=v;bh=t0;} } h=bh; left=att?100:40; }
  if(left>0)left--; n.luck=h()|1; bt=p.next(n,h); return true; }
 bool step(Nes&n){ if(!plan(n))return false; return n.ff(bt); } u8 bt=0; };
