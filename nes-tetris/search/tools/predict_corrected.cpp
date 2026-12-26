// CORRECTED AFTER THE FACT: tools/predict.cpp failed on the full run in one byte, $85, because its overrun count included 4 pictures in which the
// interrupt came at the instruction between clearing the flag and the wait loop: work finished, turn counted. Here these are not overruns. Otherwise the same file.
// Predicts the COMPLETE machine state at the end of the loop from the state at its start and arithmetic alone, then compares.
// usage: predict ROM in.bin A E periods(1..32)
#include "nes.hpp"
#include "flat.hpp"
#include <map>
typedef long long i64; static int bad=0;
static int bcdlow(int v){ return (v>>4)*10+(v&15); }
// line counter and level, one line at a time, as the code does it: decimal low byte, plain high byte, signed level test
static void line1(u8&lo,u8&hi,u8&lv){ lo++; if((lo&15)>=10){ lo+=6; if(lo>=0xA0){ lo&=15; hi++; } } if(!(lo&15)){ u8 G=(hi<<4)|(lo>>4); if((u8)(lv-G)&0x80) lv++; } }
int main(int c,char**v){ load_rom(v[1]); Nes::brq=0; long A=atol(v[3]),E=atol(v[4]); i64 C=atoi(v[5]); FILE*f=fopen(v[2],"rb"); static Nes n; n.power(0,0); long k=0; FS a,e; static Nes na; long fin=0; while(k<E){ unsigned l0=n.lag_n; int b=fgetc(f); if(b==EOF){ puts("movie too short"); return 2; } n.frame_run(b); k++; if(k>A&&n.lag_n!=l0) for(int i=0;i<Nes::nwaits;i++) if(n.nmi_pc==(u16)(Nes::waits[i]-1)) fin++; if(k==A){ flat(n,a); na=n; } } flat(n,e);
  i64 pieces=44000*C, lines=17600*C, D=C==32?99840:(3125*C+128)/256*256, T=C==32?2560:(80*C+64)/128*128, Q=0, S=lines-2*D-3*T-4*Q; static const int q7[7]={9,9,6,8,6,9,8}; // T J Z O S L I, times 800 per period
  std::map<int,int> P; const u8*m=na.ram; // predicted RAM values
  u8 lo=m[0x70],hi=m[0x71],lv=m[0x64]; for(i64 i=0;i<lines;i++) line1(lo,hi,lv); P[0x70]=lo;P[0x71]=hi;P[0x64]=lv; P[0x50]=lo;P[0x51]=hi;P[0x44]=lv;
  i64 kind[4]={S,D,T,Q}; for(int i=0;i<4;i++){ int x=(bcdlow(m[0xD8+i])+kind[i])%160; P[0xD8+i]=(x/10)<<4|x%10; } // high digit runs 0..15
  for(int i=0;i<7;i++){ int l=m[0x3F0+2*i],h=m[0x3F1+2*i]; i64 x=((i64)h*100+bcdlow(l)+800*q7[i]*C)%25600; P[0x3F0+2*i]=(x%100)/10<<4|x%10; P[0x3F1+2*i]=x/100; }
  P[0xBC]=(m[0xBC]+D+2*T+4*Q)&255; P[0x1A]=(m[0x1A]+pieces)&255; i64 F=E-A; int fc=(m[0xB1]|m[0xB2]<<8)+F&0xFFFF; P[0xB1]=fc&255;P[0xB2]=fc>>8; i64 ov=n.lag_n-na.lag_n-fin; printf("interrupts just before the wait loop, not counted as overruns: %ld\n",fin); P[0x85]=(m[0x85]+F-ov)&255;
  static const int tile[7]={0x186,0x1C6,0x206,0x246,0x286,0x2C6,0x306}; std::map<int,int> V; V[0x73]=P[0x71]; for(int i=0;i<7;i++) V[tile[i]]=P[0x3F1+2*i];
  std::vector<u8> w=a.b; for(auto&p:P) w[p.first]=p.second; for(auto&p:V) w[2048+p.first]=p.second; int chg=0; for(size_t i=0;i<w.size();i++) if(w[i]!=a.b[i]){ chg++; printf("  predicted to change: %s %02X -> %02X, actual %02X\n",e.nm[i].c_str(),a.b[i],w[i],e.b[i]); }
  for(size_t i=0;i<w.size();i++) if(w[i]!=e.b[i]){ bad++; printf("  WRONG: %s start %02X predicted %02X actual %02X\n",e.nm[i].c_str(),a.b[i],w[i],e.b[i]); }
  printf("totals: %lld pieces, %lld lines (%lld/%lld/%lld/%lld), %lld frames, %lld overruns, %lld lines per $BC step sum %lld\n",pieces,lines,S,D,T,Q,F,ov,lines,D+2*T+4*Q); printf("mod: frames/65536 rest %lld, overruns/256 rest %lld, garbage/256 rest %lld, singles/160 rest %lld, doubles/160 rest %lld, triples/160 rest %lld, pieces/256 rest %lld\n",F%65536,ov%256,(D+2*T+4*Q)%256,S%160,D%160,T%160,pieces%256);
  printf("%s: %zu state bytes, %d predicted to change, %d predicted wrongly\n",bad?"CORRECTED PREDICTION WRONG":"CORRECTED PREDICTION EXACT",w.size(),chg,bad); return bad>0; }
