// two machines with the same buttons: b = BizHawk's sample rule, m = Mesen's. Clean pads: no change of buttons at a pad read while a sample is active.
#pragma once
#include "nes.hpp"
#include "nesfast.hpp"
#define NES_HPP_DONE
#include <vector>
#include <map>
#include <string>
#include <algorithm>
#include <chrono>
#include <cmath>
using namespace std;
struct Duo{ Nes b,m; };
static void fast(Nes&n,int mes,u8 x,u8 y){ Nes::MES=mes; n.pad=x;n.pad2=y;n.boundary=0;n.badpoll=0; nf::run(n,n.cyc+60000); }
static int same(Nes&b,Nes&m){ if(b.ram[0x1C]||m.ram[0x1C]) return -1; int d=0; for(int a=0x18;a<0x800;a++){ if(a==0x100) a=0x200; if(a==0x23||(a>=0xE0&&a<=0xEF)) continue; d+=b.ram[a]!=m.ram[a]; } return d; }
// one frame for both; when a change falls on a sample, the old buttons are kept. x,y = buttons really used. false = crash or parted
static bool duo(Duo&d,u8&x,u8&y,int&unk){ static Nes s; bool ch=x!=d.b.pad||y!=d.b.pad2||x!=d.b.ram[0xF3]||y!=d.b.ram[0xF4]; u8 px=d.b.ram[0xF3],py=d.b.ram[0xF4]; if(ch) memcpy((void*)&s,(void*)&d.b,sizeof s); fast(d.b,0,x,y); if(d.b.badpoll){ if(!ch) return false; memcpy((void*)&d.b,(void*)&s,sizeof s); x=px;y=py; fast(d.b,0,x,y); if(d.b.badpoll) return false; } fast(d.m,1,x,y); if(d.m.badpoll||d.b.jam||d.m.jam) return false; int q=same(d.b,d.m); if(q>0) return false; unk= q<0? unk+1:0; return unk<8; }
