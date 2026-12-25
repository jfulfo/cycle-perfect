// The bytes that decide the future of the fight (relaxed model). Everything else is picture, sound, score, clock digits or scratch.
#pragma once
#include "relax.hpp"
#include <vector>
#include <string>
static std::vector<u16> KEY;
static void mkkey(){ auto R=[](int a,int b){ for(int i=a;i<=b;i++) KEY.push_back(i); };
  R(0x00,0x00); R(0x05,0x05); R(0x30,0x32); R(0x36,0x3D); R(0x4A,0x4C); R(0x50,0x56); R(0x58,0x5B); R(0x68,0x68); R(0x6A,0x6B); R(0x70,0x71); R(0x74,0x77); R(0x7D,0x7F);
  R(0x8E,0x9B); R(0x9D,0x9F); R(0xAB,0xAC); R(0xAF,0xB1); R(0xB4,0xBD); R(0xC0,0xC4); R(0xCF,0xCF);
  R(0x300,0x301); R(0x320,0x324); R(0x328,0x329); R(0x32A,0x32A); R(0x340,0x343); R(0x347,0x348); R(0x390,0x391); R(0x397,0x398); R(0x39E,0x39E);
  R(0x3B0,0x3B1); R(0x3C0,0x3C5); R(0x3CA,0x3CB); R(0x3D2,0x3D2); R(0x3E5,0x3E5); R(0x4D0,0x4D3); R(0x4FD,0x4FF);
  R(0x500,0x503); R(0x580,0x58F); R(0x5AF,0x5AF); R(0x5B8,0x5BC); R(0x5C5,0x5C5); R(0x5D2,0x5D2);
  R(0x344,0x344); R(0x4D,0x4D); R(0xC5,0xCA); R(0x3C9,0x3C9); R(0x504,0x50D); R(0x520,0x52D); R(0x560,0x56D); } // $344: a star is on its way ($81B7 -> $89BE); these were found missing by the whole-game search
static const int MAXK=208;
static int KN; static u8 TEMPL[2048];
static void initkey(const u8*ram){ mkkey(); KN=KEY.size(); if(KN>MAXK){ printf("key too long %d\n",KN); exit(1); } memcpy(TEMPL,ram,2048); }
static void pack(const u8*ram,u8*k){ for(int i=0;i<KN;i++) k[i]=ram[KEY[i]]; }
static void unpack(const u8*k,u8*ram){ for(int i=0;i<KN;i++) ram[KEY[i]]=k[i]; }
static void bell(Nes&n,const char*fn){ FILE*f=fopen(fn,"rb"); int ch; while((ch=fgetc(f))!=EOF) n.frame_run(ch); fclose(f); int k=0; while(!(n.ram[4]==0xFF&&n.ram[0]==1&&n.ram[0x300]==1)){ n.frame_run(0); if(++k>3000){ puts("no bell"); exit(1); } }
  if(const char*p=getenv("POKE")){ FILE*g=fopen(p,"r"); unsigned a,v; if(!g){ puts("no POKE file"); exit(1); } while(fscanf(g,"%x %x",&a,&v)==2) n.ram[a&0x7FF]=v; fclose(g); } } // POKE: other values in cells of the bell
