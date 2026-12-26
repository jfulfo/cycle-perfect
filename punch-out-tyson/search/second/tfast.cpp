// accurate against fast, whole memory (except sprites/stack), random play through the fight
#include "em.hpp"
#include <random>
#include <chrono>
int main(int c,char**v){ loadrom("../roms/punchout.nes"); std::vector<u8> in; FILE*f=fopen("local/in1.bin","rb"); int ch; while((ch=fgetc(f))!=EOF)in.push_back(ch); fclose(f);
 static Nes n,a,m; n.power(); for(int i=0;i<1740;i++) n.runframe(i<(int)in.size()?in[i]:0);
 std::mt19937 g(5); long diff=0,fr=0; int first=-1; for(int r=0;r<10;r++){ a=n; m=n; m.nmipend=false; u8 b=0; int h=0; for(int i=0;i<5000;i++){ if(!h){ static const u8 bt[]={0,0x80,0x40,8|0x80,8|0x40,4,2,1,0x10,0x80,0x40}; b=bt[g()%11]; h=1+g()%10;} h--; a.runframe(b); 
   // a is now at start of the vblank i+1: it has done the work of the NMI before. fast does the NMI first
   if(!m.ff(i?0:0)){} (void)0; 
   break; } }
 // simple form: both get the buttons of the NMI that they run
 for(int r=0;r<10;r++){ a=n; m=n; m.nmipend=false; u8 b=0; int h=0; bool bad=false; for(int i=0;i<5000&&!bad;i++){ if(!h){ static const u8 bt[]={0,0x80,0x40,8|0x80,8|0x40,4,2,1,0x10,0x80,0x40}; b=bt[g()%11]; h=1+g()%10;} h--; a.runframe(b); bool ok=m.ff(b); fr++; if(!ok){printf("fast frame failed run %d frame %d pc=%04X 1f=%02X\n",r,i,m.pc,m.ram[0x1f]);bad=true;} for(int k=0;k<2048;k++){ if(k>=0x100&&k<0x200) continue; if(a.ram[k]!=m.ram[k]){ diff++; if(first<0){first=k;printf("run %d frame %d cell %03X %02X/%02X\n",r,i,k,a.ram[k],m.ram[k]);bad=true;} } } } printf("run %d end 0=%02X falls %d %d\n",r,a.ram[0],a.ram[0x3d1],a.ram[0x3d0]); first=-1; }
 printf("frames %ld diffs %ld\n",fr,diff);
 auto t=std::chrono::steady_clock::now(); m=n; m.nmipend=false; for(int i=0;i<20000;i++) m.ff(0); printf("fast fps %.0f\n",20000/std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()); }
