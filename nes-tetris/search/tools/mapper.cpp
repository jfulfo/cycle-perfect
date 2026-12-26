// Does the MMC1 ever map the program otherwise than straight through ($8000 = first byte)? Built on a copy of emulator/nes.hpp that counts in banks() (tools/mapper.sh).   usage: mapper ROM movie PICTURES RULE ALIGN PARITY
static long PIC,CALLS,CROOKED,LAST; static unsigned long long SEEN;
#include "nes.hpp"
int main(int c,char**v){ load_rom(v[1]); Nes::findwaits(); FILE*f=fopen(v[2],"rb"); long N=atol(v[3]); Nes::brq=atoi(v[4]); Nes::parx=atoi(v[6]); static Nes n; n.power(0,atoi(v[5])); CALLS=0; for(PIC=0;PIC<N;PIC++) n.frame_run(fgetc(f));
  printf("%ld pictures: mapper registers set %ld times, last in picture %ld; program not mapped straight through after %ld of them; at the end control %02X chr %02X %02X prg %02X; control values seen:",N,CALLS,LAST,CROOKED,n.mctl,n.mchr0,n.mchr1,n.mprg); for(int i=0;i<32;i++) if(SEEN>>i&1) printf(" %02X",i); puts(""); }
