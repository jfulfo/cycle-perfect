// States of the machine written along the way ("guesses" for tools/pverify.cpp, starting points for packing). They prove nothing:
// pverify accepts one only if the plain core arrives at exactly that state from the one before.
// File: records of fixed size, the state after k pictures at record k/GSTEP; an empty record has k=0. Backing up and playing on overwrites it.
#pragma once
#include "nes.hpp"
#include <vector>
#include <string>
#include <algorithm>
enum{ GSTEP=60000 };
struct Rec{ u64 k; u32 size; int brq,parx; u32 pad_; unsigned char n[sizeof(Nes)]; };
struct GuessOut{ FILE*f=0; bool open(const char*fn){ f=fopen(fn,"r+b"); if(!f) f=fopen(fn,"w+b"); return f; }
  void at(long slot,long k,const Nes&n){ static Rec r; r.k=k; r.size=sizeof(Nes); r.brq=Nes::brq; r.parx=Nes::parx; r.pad_=0; memcpy(r.n,(const void*)&n,sizeof n); fseek(f,slot*(long)sizeof r,SEEK_SET); fwrite(&r,sizeof r,1,f); fflush(f); }
  inline void put(long k,const Nes&n){ if(k%GSTEP==0&&f&&k) at(k/GSTEP,k,n); } };
static std::vector<Rec> guesses(const char*fn,long lo,long hi){ std::vector<Rec> g; static Rec r; FILE*f=fopen(fn,"rb"); if(!f) return g; while(fread(&r,sizeof r,1,f)==1) if((long)r.k>lo&&(long)r.k<hi&&r.size==sizeof(Nes)&&r.brq==Nes::brq&&r.parx==Nes::parx) g.push_back(r); fclose(f);
  std::sort(g.begin(),g.end(),[](const Rec&a,const Rec&b){return a.k<b.k;}); g.erase(std::unique(g.begin(),g.end(),[](const Rec&a,const Rec&b){return a.k==b.k;}),g.end()); return g; }
