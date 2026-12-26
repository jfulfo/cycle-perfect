// replay ROM FILE.inp|FILE.ev START MAXFRAMES CONDITION... : plays the buttons from power-on, then none, with the plain runner; nothing is set by hand.
// CONDITION: bytes of the working memory, in hexadecimal, e.g. 18=0D,19=0B. Prints the first frame from START on in which each one holds, one after the other.
// Written for this collection.
#include "nes.hpp"
#include <vector>
#include <string>
int main(int c,char**v){
  if(c<6||!load_rom(v[1])){ puts("replay ROM FILE.inp|FILE.ev START MAXFRAMES CONDITION..."); return 1; }
  std::string fn=v[2]; int w=fn.size()>3&&fn.substr(fn.size()-3)==".ev"?5:2, start=atoi(v[3]), max=atoi(v[4]), k=5;
  FILE*f=fopen(v[2],"rb"); if(!f){ puts("no button file"); return 1; } std::vector<u8> in; int b; while((b=fgetc(f))!=EOF) in.push_back(b); fclose(f);
  if(MAPPER==5) EXPB=true; // BizHawk's answers on the open bits
  static Nes n; n.power(0); for(int i=0;i<2048;i++) n.ram[i]=(i&4)?0xFF:0; // the memory at power-on as in BizHawk
  for(int fr=1;fr<=max&&k<c;fr++){ size_t i=(size_t)(fr-1)*w; bool on=i+1<in.size(); n.pad=on?in[i]:0; n.pad2=on?in[i+1]:0; n.boundary=0; u64 lim=n.cyc+200000; while(!n.boundary&&n.cyc<lim&&!n.jam) n.one();
    if(n.jam){ printf("frame %d: the processor halts at %04X\n",fr,n.pc); return 1; }
    if(fr<start) continue; bool ok=true; for(char*p=v[k];*p;){ unsigned a,d; if(sscanf(p,"%x=%x",&a,&d)!=2) return 1; ok&=n.ram[a&0x7FF]==d; while(*p&&*p!=',') p++; if(*p) p++; }
    if(ok){ printf("frame %d: %s\n",fr,v[k]); k++; } }
  if(k<c){ printf("not reached: %s\n",v[k]); return 1; } return 0; }
