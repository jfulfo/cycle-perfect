// mkload MOVIE FROM NFR DIR [PAD]: state of the fast emulator at frame FROM -> DIR/ram.bin, loader.bin (sets registers, vector, interrupt mask, waits, jumps to PC), start.txt, in.bin
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <cstring>
typedef unsigned char u8; extern "C" { void f_init(int); void f_in(int,int); long f_time(); u8*f_mem(); void f_regs(unsigned short*); void f_setcyc(int); void f_run(); void f_regs2(unsigned short*); void f_z(u8*); int f_vec(); int f_mask(); int f_pend(); int f_cyc(); }
int main(int c,char**v){ FILE*f=fopen(v[1],"rb"); std::vector<u8> mv(20000000); size_t n=fread(mv.data(),1,mv.size(),f)/2; fclose(f); long F=atol(v[2]),N=atol(v[3]); std::string D=v[4]; int pad=c>5?atoi(v[5]):0; f_init(strtol(getenv("DIP"),0,16)); f_setcyc(0); for(long k=0;k<F;k++){ f_in(mv[2*k],mv[2*k+1]); f_run(); }
  auto W=[&](const char*nm,const void*p,size_t s){ FILE*o=fopen((D+nm).c_str(),"wb"); fwrite(p,1,s,o); fclose(o); }; W("/ram.bin",f_mem(),4096); unsigned short r[8],q[8]; u8 z[7]; f_regs(r); f_regs2(q); f_z(z); printf("frame %ld: pc %04X sp %04X cyc %d iff %d im %d halt %d ei %d vec %02X mask %d pending %d\n",F,r[0],r[1],f_cyc(),z[2],z[4],z[5],z[6],f_vec(),f_mask(),f_pend());
  static u8 m[16384]; int p=0,s=0x200; long T=0; auto B=[&](int x){ m[p++]=x; }; auto P=[&](int x){ m[s++]=x; m[s++]=x>>8; };
  P(q[0]);P(q[1]);P(q[2]);P(q[3]);P(r[3]);P(r[4]);P(r[5]);P(r[6]);P(r[7]);P(r[2]);
  long want=50688+f_cyc()+3-2+pad; // clocks from the first fetch to the fetch at PC
  // fixed part
  std::vector<u8> pre={0xF3,0x3E,(u8)f_vec(),0xD3,0,0x3E,(u8)f_mask(),0x32,0,0x50}; long tp=4+7+11+7+13; std::vector<u8> post={0x31,0,2,0xF1,8,0xC1,0xD1,0xE1,0xD9,0xC1,0xD1,0xE1,0xDD,0xE1,0xFD,0xE1,0x3E,z[0],0xED,0x47,0x3E,z[1],0xED,0x4F,0xED,0x5E,0xF1,0x31,(u8)r[1],(u8)(r[1]>>8),0xFB,0xC3,(u8)r[0],(u8)(r[0]>>8)}; long tq=10+10+4+30+4+30+14+14+7+9+7+9+8+10+10+4+10;
  long rest=want-tp-tq; for(u8 x:pre) B(x); // delay: LD DE,n (10) ; loop DEC DE (6) LD A,D (4) OR E (4) JR NZ (12/7) = 26 n - 5 ; then NOPs (4) and INC BC (6), LD A,n (7)
  long nn=(rest-10+5-40)/26; long left=rest-10-(26*nn-5); B(0x11);B(nn);B(nn>>8);B(0x1B);B(0x7A);B(0xB3);B(0x20);B(0xFB); while(left%4){ if(left%4==3||left%4==1){ B(0x3E);B(0); left-=7; } else { B(3); left-=6; } } while(left>0){ B(0); left-=4; } for(u8 x:post) B(x); printf("loader %d bytes, wanted %ld clocks, rest %ld\n",p,want,left); W("/loader.bin",m,16384); FILE*o=fopen((D+"/start.txt").c_str(),"w"); fprintf(o,"%d\n",r[0]); fclose(o);
  std::vector<u8> in; for(long k=F;k<F+N+3;k++){ in.push_back(~mv[2*k]); in.push_back(~mv[2*k+1]); } W("/in.bin",in.data(),in.size()); }
