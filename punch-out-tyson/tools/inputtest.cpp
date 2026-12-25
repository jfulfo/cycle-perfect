// Do the 14 inputs of the relaxed model cover every set of button bytes $D2-$DB the reading routine can leave behind? Random relaxed play gives states;
// in each one all 2592 sets of bytes are tried with all luck, and each outcome (reduced state, health) must also be an outcome of one of the 14.
// usage: inputtest start.bin states seed dropintent [file of states: phase byte + key, from clos]   (dropintent >=0: control, that input is left out and must be missed)
#include "../src/canon.hpp"
#include <random>
#include <set>
#include <map>
#include <string>
static void fix(u8*r){ r[0x398]=r[0x399]=0x40; r[0x391]=r[0x392]=0x60; r[0x323]=1; r[0x324]=5; r[0x321]=r[0x322]=0; r[0x397]=0; r[0x390]=1; if(r[0x347]>8) r[0x347]=0xFF; }
int main(int c,char**v){ load_rom(ROMFILE); Rx::init(); static Nes n; n.power(0,0); bell(n,v[1]); static Rx m; m.from(n); u8 l0[1]; for(int i=0;i<3;i++) m.frame(INT[0],l0,0); static u8 s0[2048],b[2048],c2[2048]; memcpy(s0,m.ram,2048); u8 sp=m.s; initkey(s0); std::mt19937 r(atoi(v[3])); int N=atoi(v[2]),drop=atoi(v[4]);
  std::vector<std::vector<u8>> W; for(int d=0;d<16;d++) for(int e=0;e<2;e++) for(int A=0;A<3;A++) for(int B=0;B<3;B++) for(int S=0;S<3;S++) for(int L=0;L<3;L++){ u8 z[10]={(u8)d,(u8)(d?(e?0x81:1):(e?1:0)),(u8)(A?0x80:0),(u8)(A==2?0x81:A),(u8)(B?0x40:0),(u8)(B==2?0x81:B),(u8)(S?0x10:0),(u8)(S==2?0x81:S),(u8)(L?0x20:0),(u8)(L==2?0x81:L)}; W.push_back(std::vector<u8>(z,z+10)); }
  std::map<std::string,int> miss; long missed=0,tried=0,outs=0; std::map<int,int> acts; int st=0; memcpy(b,s0,2048); int age=0; bool star=false;
  FILE*sf=c>5?fopen(v[5],"rb"):0; std::vector<u8> SF; if(sf){ fseek(sf,0,2); SF.resize(ftell(sf)); rewind(sf); fread(SF.data(),1,SF.size(),sf); } size_t ns=SF.size()/(KN+1); static u8 TP[2048]; memcpy(TP,s0,2048); fix(TP);
  while(st<N){ if(ns){ const u8*k=&SF[(r()%ns)*(KN+1)]; memcpy(b,TP,2048); unpack(k+1,b); fix(b); b[0x302]=k[0]; if(r()%4==0) b[0x342]=1; st++; acts[b[0x50]]++; } else { // one more state of a random line
    { u8 l[8]; for(auto&x:l) x=(r()&1)?r()&1:r()&7; int ii=0; if((b[0x50]&0x7F)==1){ int q=r()%12; ii=q<4?6+q:q==4?2:q==5?4:q==6?1:q==7?3:q==8?5:0; } else if(r()%3==0) ii=r()%NINT; m.load(b); m.s=sp; bool ok=m.frame(INT[ii],l,8); if(!ok||m.ram[0]!=1||m.ram[0x391]==0||++age>2600){ memcpy(b,s0,2048); age=0; star=r()&1; continue; } memcpy(b,m.ram,2048); fix(b); if(star) b[0x342]=1; }
    if(r()%8) continue; st++; acts[b[0x50]]++; }
    auto run=[&](const Intent&I,const u8*ov,std::set<std::string>&S){ u8 lk[24]; int nl=0; m.OV=ov; while(1){ m.load(b); m.s=sp; bool ok=m.frame(I,lk,nl); tried++; int used=m.usedluck; for(int q=nl;q<used;q++) lk[q]=0; u8 k[MAXK]; std::string z; if(!ok) z="bad"; else { z+=(char)m.ram[0]; z+=(char)m.ram[0x398]; z+=(char)m.ram[0x391]; memcpy(c2,m.ram,2048); if(m.ram[0]==1&&m.ram[0x391]){ fix(c2); canon(c2); } pack(c2,k); z.append((char*)k,KN); } S.insert(z); int q=used-1; while(q>=0&&lk[q]+1>=m.opt[q]) q--; if(q<0) break; lk[q]++; nl=q+1; } m.OV=0; };
    std::set<std::string> a; for(int i=0;i<NINT;i++) if(i!=drop) run(INT[i],0,a); outs+=a.size(); for(auto&w:W){ std::set<std::string> s; run(INT[0],w.data(),s); for(auto&z:s) if(!a.count(z)){ missed++; char t[80]; sprintf(t,"act %02X D2=%X D3=%02X A=%02X B=%02X S=%02X Sel=%02X",b[0x50],w[0],w[1],w[3],w[5],w[7],w[9]); miss[t]++; break; } } }
  printf("%d states (%zu of Mac's actions), %ld frames run, %ld outcomes of the 14 inputs; missed %ld\n",st,acts.size(),tried,outs,missed); int j=0; for(auto&x:miss) if(j++<40) printf("  %s: %d\n",x.first.c_str(),x.second); }
