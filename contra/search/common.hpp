#pragma once
#include "nes.hpp"
#include <vector>
#include <map>
#include <set>
#include <string>
#include <chrono>
#include <algorithm>
using namespace std;
static u64 R; static u32 rnd(){ R^=R<<13; R^=R>>7; R^=R<<17; return (u32)(R>>16); }
// one frame of input. k bit0: BY HAND $30=l before the frame; bit1: BY HAND lives=9; bit2: BY HAND weapons=w
struct Ev{ u8 a,b,k,l,w; };
static u8 LEGAL[0x20000]; static int nested; static u8 nestS; static u16 nestpc; static long long endcyc; static u32 offl; static u16 offpc,offfrom; static u8 offbank,offS;
static inline void step1(Nes&n){ u16 pc=n.pc; if(pc==0xC0AD) endcyc=n.cyc; u32 k=n.nmis; if(pc>=0x8000&&n.nmi_at>n.cyc-1){ u32 o=n.romoff(pc); if(!LEGAL[o]&&!offl){ offl=1; offpc=pc; offfrom=n.lastpc; offbank=o>>14; offS=n.s; } } n.one(); if(n.nmis!=k&&pc>=0xC0AF&&pc<=0xC0B5){ nested=1; nestS=n.s; nestpc=pc; } }
static void frame(Nes&n,const Ev&e){ if(e.k&1) n.ram[0x30]=e.l; if(e.k&2) n.ram[0x32]=n.ram[0x33]=9; if(e.k&4){ n.ram[0xaa]=e.w; n.ram[0xab]=e.w; }
  n.pad=e.a; n.pad2=e.b; n.boundary=0; n.polled=0; u64 lim=n.cyc+200000; nested=0; endcyc=-1; offl=0;
  while(!n.boundary&&n.cyc<lim&&!(n.trip&~T_MISALIGN)&&!offl) step1(n);
  if(n.boundary&&n.nmi_at!=NEVER) for(int i=0;i<4&&n.nmi_at!=NEVER;i++) step1(n);
  if(!n.polled) n.lag++; }
static void save(const string&fn,const vector<Ev>&x){ FILE*f=fopen(fn.c_str(),"wb"); fwrite(x.data(),sizeof(Ev),x.size(),f); fclose(f); }
static vector<Ev> loadev(const string&fn){ vector<Ev> x; FILE*f=fopen(fn.c_str(),"rb"); if(!f) return x; Ev e; while(fread(&e,sizeof e,1,f)==1) x.push_back(e); fclose(f); return x; }
static bool loadlegal(const char*fn){ FILE*f=fopen(fn,"rb"); if(!f) return false; size_t k=fread(LEGAL,1,sizeof LEGAL,f); fclose(f); return k>0; }
static int FSOFF=3; // start phase of the picture chip, fitted to BizHawk
static int CYOFF=1; // first cycle number
static void boot(Nes&n){ static bool once=false; if(!once){ once=true; Nes::DT0=1021; Nes::DMAP=1; auto E=[](const char*k,int&x){ if(getenv(k)) x=atoi(getenv(k)); }; E("FS",FSOFF);E("RX",Nes::RX);E("S1",Nes::S1);E("S2",Nes::S2);E("CY",CYOFF);E("DT0",Nes::DT0);E("RK",Nes::RK);E("RS",Nes::RS);E("EB",Nes::EB);E("DMAP",Nes::DMAP);E("NLAT",Nes::NLAT); }
  n.power(0); for(int i=0;i<2048;i++) n.ram[i]=(i&4)?0xFF:0; n.cyc+=CYOFF; n.fs+=FSOFF; n.at(0,0); }
