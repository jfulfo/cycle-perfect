// The fixed test: ONLY the frame length is by hand. The processor waits at the window until the frame interrupt comes; registers, flags, stack, banks, controller bytes stay as play left them.
#pragma once
#include "nes.hpp"
#include <vector>
#include <map>
#include <string>
#include <algorithm>
#include <chrono>
using namespace std;
static bool isbad(Nes&n,u16 p){ if(p==0xFD7B) return (n.pm[0]>>13)!=(n.a&15); if(p==0xFD84||p==0xFDBC) return (n.pm[1]>>13)!=(n.y&15)&&(n.y&15)!=13; return false; }
static bool stall(Nes&n){ u64 lim=n.cyc+32000; while(n.nmi_at>n.cyc-Nes::NLAT-n.brt){ if(n.cyc>=n.dmc_next) n.dmcsteal(); else n.cyc++; if(n.cyc>n.ev) n.sync(n.cyc-1); if(n.cyc>lim) return false; } return true; }
static vector<u8> readinp(const char*fn){ FILE*f=fopen(fn,"rb"); vector<u8> in; int a; while((a=fgetc(f))!=EOF) in.push_back(a); fclose(f); return in; }
