// common parts for designed runs: exact emulator, real hit by buttons only, then one chosen pad pair per pad-reading frame
#pragma once
#include "stall.hpp"
#include <string>
#include <functional>
struct Run{ Nes n; vector<pair<u8,u8>> L; bool dead=false;
  // from a state at a frame boundary: hold (x,y) until a frame has read the pads, stop at the next boundary
  bool step(u8 x,u8 y,int maxf=16){ n.pad=x;n.pad2=y; bool rd=false; for(int f=0;f<maxf;f++){ L.push_back({x,y}); n.boundary=0; while(!n.boundary&&!n.jam){ if(n.pc==0xFCFC) rd=true; n.one(); } if(n.jam){ dead=true; return false; } if(rd) return true; } dead=true; return false; }
  bool toboundary(){ n.boundary=0; while(!n.boundary&&!n.jam) n.one(); return !n.jam; } };
// loads INP, runs to the interrupt in the window; then to the end of that frame. len = frames taken from the file
static bool loadhit(const char*f,Run&r,vector<u8>&in,int&len){ in=readinp(f); int N=in.size()/2; Nes&n=r.n; n.power(0); r.L.clear(); r.dead=false; for(int i=0;i<N+1;i++){ n.pad=i<N?in[2*i]:0; n.pad2=i<N?in[2*i+1]:0; n.boundary=0; while(!n.boundary){ bool w=n.pc==0xFD7B&&(n.ram[0x1C]&0x80)&&(n.pm[0]>>13)!=(n.a&15)&&n.ram[0x7E9]==0x25; u32 nm=n.nmis; n.one(); if(w&&n.nmis!=nm){ len=i; return true; } if(n.jam) return false; } } return false; }
static void saveinp(const char*o,vector<u8>&in,int len,vector<pair<u8,u8>>&L,int zeros){ FILE*b=fopen(o,"wb"); fwrite(in.data(),1,2*len,b); for(auto&p:L){ fputc(p.first,b); fputc(p.second,b); } for(int k=0;k<2*zeros;k++) fputc(0,b); fclose(b); }
