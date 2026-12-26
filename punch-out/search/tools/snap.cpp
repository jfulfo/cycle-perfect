// Plays an input file from power-on and writes for each picture 2048 bytes of memory + s + prg (record 2050 bytes, record i = after picture i+1). usage: snap in out pictures
#include "../src/boot.hpp"
int main(int c,char**v){ load_rom(ROMFILE); auto in=readf(v[1]); FILE*o=fopen(v[2],"wb"); int N=atoi(v[3]); static Nes n; n.power(0,0); for(int i=0;i<N;i++){ n.frame_run(i<(int)in.size()?in[i]:0); fwrite(n.ram,1,2048,o); u8 z[2]={(u8)n.s,(u8)n.prg}; fwrite(z,1,2,o); } fclose(o); }
