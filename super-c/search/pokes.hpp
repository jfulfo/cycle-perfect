// four pad frames that write one byte to zero page from the closed loop; which = 'Y' (previous pad 1 = 84) or 'X' (previous 86)
#pragma once
#include "chain.hpp"
static bool poke(Run&r,char w,u8 z,u8 v){ return w=='Y'? r.step(0xA0,v)&&r.step(0x84,z)&&r.step(0x80,z)&&r.step(0xA4,v) : r.step(0xA2,v)&&r.step(0x86,z)&&r.step(0x82,z)&&r.step(0xA6,v); }
// first: from the closing frame (pad 1 = 84/86) to the state after a write
static bool settle(Run&r,char w){ return w=='Y'? r.step(0x80,0xF3)&&r.step(0xA4,0xF3) : r.step(0x82,0xF3)&&r.step(0xA6,0xF3); }
