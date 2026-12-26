// Plays INPUT in the emulator and compares the state (after canon) with line picture NR of a line file. usage: linecheck INPUT LINE NR
#include "../src/sim.hpp"
#include "../src/boot.hpp"
#include "../src/canon.hpp"
int main(int c,char**v){ load_rom(ROMFILE); auto in=readf(v[1]),ln=readf(v[2]); int nr=atoi(v[3]); mkkey(); KN=KEY.size(); size_t R=12+KN+6; static Nes n; n.power(0,0); for(u8 x:in) n.frame_run(x); static u8 q[2048]; memcpy(q,n.ram,2048); canon(q); const u8*K=&ln[(nr-1)*R+12]; int d=0; for(int z=0;z<KN;z++) if(q[KEY[z]]!=K[z]){ printf(" %03X:%02X/%02X",KEY[z],q[KEY[z]],K[z]); d++; } printf(" | %d differ (real/line)\n",d); }
