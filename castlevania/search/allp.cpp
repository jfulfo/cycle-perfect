#include "state.hpp"
#include "nesfast.hpp"
#include <vector>
#include <map>
#include <set>
#include <string>
#include <array>
#include <algorithm>
#include <ctime>
using namespace std; static Nes a,h,b,s0,s1,s2,arr;
static u64 rs; static unsigned rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs>>20; }
static bool bad(int p){ return p>=0x2000&&p<0x8000; } static bool padpc(int p){ if(p>=0x2000) return false; p&=0x7FF; return p>=0xF5&&p<=0xF8; }
static bool opp(int p){ return (p&3)==3||(p&12)==12; } static bool cn(Nes&n){ return n.ram[0x1B]&&((n.pm[0]>>14)&7)==5; }
static int D[256];
static void dist(){ for(int i=0;i<256;i++) D[i]=99; D[0x12]=0; for(int r=0;r<12;r++) for(int v=0;v<256;v++){ int o[8]={(v*2)&255,(v*2+1)&255,v>>1,v>>1|128,(v+1)&255,(v+255)&255,v,v}; for(int z:o) if(D[z]+1<D[v]) D[v]=D[z]+1; } }
struct Play{ int f0,lock; vector<pair<u8,u8>> in; int val; };
static bool toPads(Nes&n){ int k=0; bool st=false; for(;k<4000;k++){ if(n.pc==0x838A) st=true; if(st&&padpc(n.pc)) return true; n.trip=0; n.one(); if(n.jam||bad(n.pc)) return false; } return false; }
static u8 rp(){ static const u8 DD[9]={0,1,2,4,8,5,6,9,10}; u8 p=DD[rnd()%9]; if(rnd()%3==0) p|=0x40; if(rnd()%3==0) p|=0x80; if(rnd()%30==0) p|=0x20; return p; }
// strict: 0 no, 1 plays on, 2 ending runs
static int strict(Nes&n,int p1,int p2){ bool rd=false,en=false; for(int fr=0;fr<13;fr++){ if(fr==1){ n.pad=0; n.pad2=0; } if(fr==4){ n.pad=0x41; n.pad2=0x82; } if(fr==7){ if(n.ram[0xF7]==0x41&&n.ram[0xF8]==0x82) rd=true; n.pad=n.pad2=0; } if(fr==7&&!rd) return 0; n.boundary=0; u64 e=n.cyc+90000; while(!n.boundary&&n.cyc<e){ n.trip=0; n.one(); if(n.jam||bad(n.pc)) return 0; } if(cn(n)) return n.ram[0x18]==5&&rd?1:0; if(n.ram[0x18]==0x0F&&n.ram[0x19]>=1&&n.ram[0x19]<9) en=true; } if(en) return 2; return n.ram[0x18]==5&&n.ram[0x19]==6&&n.pc>=0x8000?1:0; }
// 0 no; 1 loader run but stuck; 2 ending moves on to step 3
static int follow(Nes&n,int*why){ bool ld=false; for(int k=0;k<1200;k++){ n.trip=0; n.one(); if(n.jam||bad(n.pc)) return 0; if(n.pc>=0xC7C0&&n.pc<=0xC7F8) ld=true; } if(!ld&&n.ram[0x18]!=0x0F&&n.ram[0x18]!=0x0C) return 0; n.pad=n.pad2=0; for(int fr=0;fr<240;fr++){ n.boundary=0; u64 e=n.cyc+90000; while(!n.boundary&&n.cyc<e){ n.trip=0; n.one(); if(n.jam||bad(n.pc)){ *why=1; return 1; } } if(n.ram[0x18]==0x0F&&n.ram[0x19]>=3&&n.ram[0x19]<9) return 2; if(fr>60&&n.ram[0x18]!=0x0F&&n.ram[0x18]!=0x0C){ *why=2; return 1; } if(fr>90&&n.ram[0x18]==0x0F&&n.ram[0x19]==0){ *why=(n.ctrl&0x80)?3:4; return 1; } } *why=5; return 1; }

struct Ind{ vector<u8> in; int sc; int at; int key; };
static bool okc(int c,int d){ switch(c){ case 0x0C: return (d>=0x80&&d<=0x87)||d==0x89||d==0x8B||d==0x91||(d>=0x93&&d<=0x97); case 0x0E: return (d>=0xC0&&d<=0xC7)||d==0xC9||d==0xD1||(d>=0xD3&&d<=0xD7); case 0x11: return d==0x21||(d>=0x23&&d<=0x29)||d==0x2B||d==0x30||d==0x31||(d>=0x33&&d<=0x37); case 0x0D: return d==0xAB||d==0xB3; } return false; }
static bool tgt(Nes&n){ int w=n.ram[0x15B]; return okc(n.ram[0x36],n.ram[0xFD])&&(w==0x0F||w==8||w==0x0A||w==0x0C||w==0x0D)&&n.ram[0x18]==5&&n.ram[0x28]==5; }
// one frame; returns latest cycle at which bank 5 was in while busy
static int fr1(Nes&n){ n.boundary=0; u64 st=n.cyc; int last=0; for(int t=16000;t<=26000;t+=2000){ nf::run(n,st+t); if(n.boundary||n.jam) return last; if(!n.ram[0x1B]){ nf::run(n,st+90000); return last; } if(((n.pm[0]>>14)&7)==5) last=t; } while(!n.boundary&&!n.jam&&n.cyc<st+29900){ if(((n.pm[0]>>14)&7)==5) last=n.cyc-st; else if(!n.ram[0x1B]) break; n.trip=0; for(int k=0;k<4&&!n.boundary;k++) n.one(); } if(!n.boundary&&!n.jam) nf::run(n,st+90000); return last; }
static int landing(Nes&n){ h=n; bool st=false; for(int g=0;g<4000&&!h.jam;g++){ if(h.pc==0x838A) st=true; if(st&&h.pc!=0x838A) return h.pc; h.trip=0; h.one(); } return 0; }
static int bonus(Nes&n){ int b=0; if(n.ram[0x244]!=0xF4) b+=4000; else return -9000+(rnd()%300); if(landing(n)==0x0202) b+=3000; if(b==7000) b+=1000+(rnd()%400); return b; }

// allp ROM dir part parts out files.. : every pressable pad pattern on each pad crash; ending test = follow; then real buttons
int main(int c,char**v){ load_rom(v[1]); Nes::BUSY=0x1B; Nes::ODOT=4; int part=atoi(v[3]),parts=atoi(v[4]); rs=88172645463325252ull^(u64(part+7)*0x9E3779B97F4A7C15ull); static bool OPC[65536]; int saved=0; map<string,int> done;
 for(int f=6;f<c;f++){ if((f-6)%parts!=part) continue; FILE*u=fopen(v[f],"rb"); if(!u) continue; int f0; fread(&f0,4,1,u); vector<u8> in(4000); in.resize(fread(in.data(),1,4000,u)); fclose(u); static Nes sn[8]; load_state(a,v[2],f0,5); int i=0; for(;i<(int)in.size()&&!cn(a);i++){ if(i+6>=(int)in.size()) sn[i+6-(int)in.size()]=a; a.pad=in[i]; a.pad2=0; a.boundary=0; nf::run(a,a.cyc+90000); if(a.jam) break; } if(!cn(a)||i!=(int)in.size()) continue; arr=a; if(!toPads(arr)) continue; char ty[80]; sprintf(ty,"%02X/%02X y%02X A%02X X%02X Y%02X S%02X",a.ram[0x36],a.ram[0xFD],a.ram[0x244],arr.a,arr.x,arr.y,arr.s); long tot=0,ld=0; int W[10]={0}; vector<array<u8,4>> hit; time_t T0=time(0);
  for(int H=0;H<256;H++) if(!opp(H)&&!(H&0x10)) for(int N=H;;N=(N-1)&H){ for(int q=0;q<256;q++) for(int w=q;;w=(w-1)&q){ if(!opp(q)){ tot++; h=arr; h.ram[0xF5]=N; h.ram[0xF6]=w; h.ram[0xF7]=H; h.ram[0xF8]=q; h.pad=H; h.pad2=q; int why=0,r=follow(h,&why); if(r){ ld++; W[r==2?9:why]++; if(r==2) hit.push_back({(u8)N,(u8)w,(u8)H,(u8)q}); } } if(!w) break; } if(!N) break; }
  printf("%s | %s: %ld patterns, loader or mode %ld (halt %d other %d on %d off %d else %d) ENDING BY HAND PADS %zu, %ld s",v[f]+7,ty,tot,ld,W[1],W[2],W[3],W[4],W[5],hit.size(),(long)(time(0)-T0)); for(size_t k=0;k<hit.size()&&k<4;k++) printf(" %02X %02X %02X %02X",hit[k][0],hit[k][1],hit[k][2],hit[k][3]); puts(""); fflush(stdout);
  int n=in.size(),got=0; for(auto&t:hit){ if(got>=6) break; for(int tr=0;tr<60;tr++){ Nes&b0=sn[2]; h=b0; vector<pair<u8,u8>> o; for(int k=0;k<n;k++) o.push_back({in[k],0}); int back=1+rnd()%3; for(int k=1;k<=back;k++){ int pv=(tr%3==0?0:in[n-1-k])&~t[0]; if(tr%3==2){ int ex=rp()&~t[0]&0xCF; if(!opp(pv|ex)) pv|=ex; } pv|=(t[2]&~t[0]); if(opp(pv)) pv=t[2]&~t[0]; o[n-1-k]={(u8)pv,(u8)(t[3]&~t[1])}; } o[n-1]={t[2],t[3]}; bool bad1=false; for(int k=n-4;k<n;k++){ if(cn(h)){ bad1=true; break; } h.pad=o[k].first; h.pad2=o[k].second; h.boundary=0; nf::run(h,h.cyc+90000); if(h.jam){ bad1=true; break; } } if(bad1||!cn(h)||!toPads(h)) continue; if(h.ram[0xF5]!=t[0]||h.ram[0xF6]!=t[1]||h.ram[0xF7]!=t[2]||h.ram[0xF8]!=t[3]) continue; int why; if(follow(h,&why)!=2) continue; got++; char fn[300]; sprintf(fn,"%s_%d_END%d.in2",v[5],part,saved++); FILE*u=fopen(fn,"wb"); int xx[3]={f0,n,n}; fwrite(xx,4,3,u); fwrite(o.data(),2,n,u); fclose(u); printf("REAL ENDING frame %d %s pads %02X %02X %02X %02X %s\n",f0+n-1,ty,t[0],t[1],t[2],t[3],fn); fflush(stdout); break; } } } }
