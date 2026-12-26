// Any earlier history of the machine at once: BACK pictures before the bell (just before the opponent is loaded) ALL cells get random values, except a short list; the run goes on.
// Are the cells that matter at the bell (list) the same as in the untouched run? An earlier fight can act only through these cells (and the picture memory, which the fight logic does not read).
// usage: prefight start.bin listfile BACK RUNS keepcell(hex)...     control: leave one keepcell out
#include "../src/key.hpp"
#include <map>
#include <random>
int main(int c,char**v){ load_rom(ROMFILE); std::vector<u8> in; FILE*f=fopen(v[1],"rb"); int ch; while((ch=fgetc(f))!=EOF) in.push_back(ch); fclose(f); std::vector<int> L; f=fopen(v[2],"r"); int a; while(fscanf(f,"%x",&a)==1) L.push_back(a); fclose(f); int BK=atoi(v[3]),R=atoi(v[4]); bool keep[2048]={0}; for(int i=5;i<c;i++) keep[strtol(v[i],0,16)]=true;
  auto B=[](Nes&n){ return n.ram[4]==0xFF&&n.ram[0]==1&&n.ram[0x300]==1; }; static Nes n,s,r; n.power(0,0); int T=0; while(!B(n)){ n.frame_run(T<(int)in.size()?in[T]:0); T++; } r=n; n.power(0,0); for(int t=0;t<T-BK;t++) n.frame_run(t<(int)in.size()?in[t]:0); s=n;
  std::mt19937 g(5); int nb=0,other=0,same=0; std::map<int,int> D; for(int k=0;k<R;k++){ n=s; int m=0; for(int x=0;x<2048;x++) if(!keep[x]){ n.ram[x]=k==0?0xFF:g(); m++; } int t=T-BK; bool ok=true; for(;;){ n.frame_run(t<(int)in.size()?in[t]:0); t++; if(B(n)) break; if(t>T+900){ ok=false; break; } } if(!ok){ nb++; continue; } if(n.ram[1]!=r.ram[1]){ other++; continue; } int d=0; for(int y:L) if(n.ram[y]!=r.ram[y]){ D[y]++; d++; } same+=!d; }
  int K=0; for(bool q:keep) K+=q; printf("runs %d, cells random %d, no bell %d, other opponent %d, all %zu cells the same %d; cells that differ:",R,2048-K,nb,other,L.size(),same); for(auto&x:D) printf(" %03X:%d",x.first,x.second); puts(""); }
