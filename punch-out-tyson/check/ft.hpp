#pragma once
#include "play.hpp"
#include <fstream>
#include <memory>
// a fight = start (0 bell of the password start, 1 bell of the whole-game movie) + one (button byte, luck) for each picture. luck 0 = the game's own random number.
// No health and no other cell is ever set by hand here.
#pragma pack(push,1)
struct Pic{ u8 b; u32 l; };
#pragma pack(pop)
struct Fight{ u8 start,kind; std::vector<Pic> p; };
inline std::vector<u8> movieinput(){ std::ifstream f("local/movie.txt",std::ios::binary); std::string s((std::istreambuf_iterator<char>(f)),{}); std::vector<u8> in; size_t i=0; while((i=s.find("\n|",i))!=s.npos){ i++; std::string l=s.substr(i,14); u8 b=0; const u8 k[8]={8,4,2,1,0x10,0x20,0x40,0x80}; for(int j=0;j<8;j++) if(l[4+j]!='.') b|=k[j]; in.push_back(b);} return in; }
inline bool atbell(const u8*r){ return r[4]==0xff&&r[0]==1&&r[0x300]==1; }
struct Starts{ Nes s[2]; std::vector<u8> mv; }; // mv = movie buttons after the bell picture
inline void loadstarts(Starts&S){ // made once by the accurate emulator, then kept in a file of mine
 std::vector<u8> in=movieinput(); FILE*f=fopen("local/starts.nes","rb"); u32 off=0; if(f&&fread(S.s,sizeof(Nes),2,f)==2&&fread(&off,4,1,f)==1){ fclose(f); } else { if(f)fclose(f); static Nes n; std::vector<u8> pw; FILE*h=fopen("local/in1.bin","rb"); int ch; while((ch=fgetc(h))!=EOF)pw.push_back(ch); fclose(h);
  n.power(); for(size_t k=0;;k++){ n.runframe(k<pw.size()?pw[k]:0); if(atbell(n.ram)){ S.s[0]=n; break; } } n.power(); bool in13=false; for(size_t k=0;k<in.size();k++){ u8 a=atbell(n.ram); n.runframe(in[k]); if(atbell(n.ram)&&!a&&n.ram[1]==0xd){ in13=true; S.s[1]=n; off=k+1; } } if(!in13) printf("no movie bell\n"); for(auto&q:S.s){ q.nmipend=false; q.fast=true; q.hk=0; q.luck=0; } f=fopen("local/starts.nes","wb"); fwrite(S.s,sizeof(Nes),2,f); fwrite(&off,4,1,f); fclose(f); }
 for(auto&q:S.s) q.hk=0; S.mv.assign(in.begin()+off,in.end()); }
inline void savefight(FILE*f,const Fight&x){ u32 n=x.p.size(); fwrite(&x.start,1,1,f); fwrite(&x.kind,1,1,f); fwrite(&n,4,1,f); fwrite(x.p.data(),sizeof(Pic),n,f); }
inline bool loadfight(FILE*f,Fight&x){ u32 n; if(fread(&x.start,1,1,f)!=1||fread(&x.kind,1,1,f)!=1||fread(&n,4,1,f)!=1)return false; x.p.resize(n); return fread(x.p.data(),sizeof(Pic),n,f)==n; }
