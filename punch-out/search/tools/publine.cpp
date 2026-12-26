// Writes a stretch of the published run in the format of tools/bfs.cpp LINE=, first byte = the raw buttons (realfollow with PUB=1 reads it so). usage: publine INPUT ALLRAM FROMPICTURE TOPICTURE OUT
#include "../src/sim.hpp"
#include "../src/boot.hpp"
#include "../src/canon.hpp"
int main(int c,char**v){ load_rom(ROMFILE); auto in=readf(v[1]); long P=atol(v[3]),Q=atol(v[4]); mkkey(); KN=KEY.size(); FILE*g=fopen(v[2],"rb"),*f=fopen(v[5],"wb"); static u8 z[2050]; fseek(g,2050L*P,SEEK_SET); for(long p=P+1;p<=Q;p++){ if(fread(z,1,2050,g)!=2050) return 1; u8 e[12]={0}; e[0]=p-1<(long)in.size()?in[p-1]:0; fwrite(e,1,12,f); u8 clk[6]; memcpy(clk,z+0x302,6); canon(z); for(u16 q:KEY) fputc(z[q],f); fwrite(clk,1,6,f); } fclose(f); printf("%ld pictures\n",Q-P); }
