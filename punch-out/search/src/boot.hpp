// Start of any of the 14 fights for study: power-on, the Tyson password, and the number of the opponent ($01) exchanged as soon as it is set.
// This is NOT a real way into the fight; it gives the same code and data as the real one.
#pragma once
#include "nes.hpp"
#include <vector>
static const char*OPN[14]={"Joe","Kaiser","Honda1","Don1","Hippo","Tiger","Bull1","Honda2","Soda","Bull2","Don2","Sandman","Macho","Tyson"};
static std::vector<u8> readf(const char*fn){ std::vector<u8> v; FILE*f=fopen(fn,"rb"); if(!f){ printf("no %s\n",fn); exit(1); } int c; while((c=fgetc(f))!=EOF) v.push_back(c); fclose(f); return v; }
static bool bellnow(const Nes&n){ return n.ram[4]==0xFF&&n.ram[0]==1&&n.ram[0x300]==1; }
// returns the picture of the bell; wait: extra pictures before the fight card is left (other random numbers)
static int bootfight(Nes&n,int k,int wait=0,const char*fn="local/tyson.in"){ static std::vector<u8> in=readf(fn); n.power(0,0); int i=0; bool done=false; size_t sz=in.size(); size_t cut=sz-4;
  for(;i<6000;i++){ u8 b; if(i<(int)cut) b=in[i]; else if(i<(int)cut+wait) b=0; else b= i-wait<(int)sz? in[i-wait]:0; n.frame_run(b); if(!done&&n.ram[1]==13){ n.ram[1]=k; done=true; } if(bellnow(n)) return i+1; } return -1; }
