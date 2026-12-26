#pragma once
#include "z8002.hpp"
struct Machine{ Shared sh; Cpu c[2]; int clkA,clkB;
  void init(const u16*r1,const u16*r2,bool mameDab){ memset(this,0,sizeof*this); for(int i=0;i<2;i++){c[i].rom=i?r2:r1;c[i].id=i+1;c[i].mameDab=mameDab;c[i].nviEnable=true;} attach(); }
  void attach(){c[0].sh=c[1].sh=&sh;}
  void vblank(){for(auto&x:c)if(x.nviEnable)x.req=true;}
  void line(int order=0){c[order].run(192);c[order^1].run(192);} };
bool loadRoms(const char*dir,const char*set,u16*r1,u16*r2);
