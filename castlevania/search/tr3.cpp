// tr3 ROM inp idx p1 p2 new2 bizhawk.txt : own trace of RAM code against BizHawk's
#include "state.hpp"
#include <vector>
#include <string>
using namespace std; static Nes a;
int main(int c,char**v){ load_rom(v[1]); Nes::BUSY=0x1B; Nes::ODOT=c>8?atoi(v[8]):4; int sk=c>9?atoi(v[9]):5; FILE*u=fopen(v[2],"rb"); int f0; fread(&f0,4,1,u); vector<u8> in(4000); in.resize(fread(in.data(),1,4000,u)); fclose(u); int idx=atoi(v[3]),p1=strtol(v[4],0,16),p2=strtol(v[5],0,16),n2=strtol(v[6],0,16); if(c>10) Nes::OBD=atoi(v[10]); load_state(a,"all/b",f0,sk);
 struct R{int n,pc,b,A,X,Y,S;}; vector<R> B; FILE*g=fopen(v[7],"r"); char l[300]; while(fgets(l,300,g)){ R r; if(sscanf(l,"%d %x %x A%x X%x Y%x S%x",&r.n,&r.pc,&r.b,&r.A,&r.X,&r.Y,&r.S)==7) B.push_back(r); } size_t k=0; int diff=0;
 for(int i=0;i<idx+6;i++){ if(i==idx-1) a.pad2=p2&~n2; if(i<idx) a.pad=in[i]; else { a.pad=p1; a.pad2=p2; } a.boundary=0; u64 e=a.cyc+90000; while(!a.boundary&&a.cyc<e){ if(a.pc<0x2000&&i>=idx-2){ if(k<B.size()){ R&r=B[k]; bool same=r.pc==a.pc&&r.A==a.a&&r.X==a.x&&r.Y==a.y&&r.S==a.s; if(!same){ if(diff<12) printf("step %zu frame %d: own %04X %02X A%02X X%02X Y%02X S%02X | BizHawk %d %04X %02X A%02X X%02X Y%02X S%02X\n",k,f0+i,a.pc,a.ram[a.pc&0x7FF],a.a,a.x,a.y,a.s,r.n,r.pc,r.b,r.A,r.X,r.Y,r.S); diff++; } } k++; } a.trip=0; a.one(); if(a.jam) break; } if(a.jam){ printf("halt at %04X\n",a.pc); break; } }
 printf("own %zu, BizHawk %zu RAM instructions, %d different; mode %02X step %02X stage %02X\n",k,B.size(),diff,a.ram[0x18],a.ram[0x19],a.ram[0x28]); }
