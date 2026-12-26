// Margin of every picture of a movie, the worst over both branch rules, both sprite-copy parities and all dot positions.
// A picture is critical if the game's work is not finished when the interrupt comes, or ends less than 60 cycles before it. Each critical picture is played again with the
// interrupt moved by 1, 2, .. dots (a third of a cycle) to both sides, 4 times (rule x parity). After 12 pictures the game (board, pieces, lines, level, score, random number)
// must be the one of the unmoved run under the movie's own rule. One thread (rule and parity are global in the emulator).
// Rule and parity are switched from the critical interrupt on; the run up to there has the given RULE, ALIGN and parity (environment PAR).
// usage: scan4 ROM movie FROM TO ALIGN RULE CAP LIST       CAP: cycles at which the measuring stops; LIST: critical pictures with a margin below this are listed
#include "nes.hpp"
#include "game.hpp"
#ifdef FAST
#include "fast.hpp"
#define PLAY(n,b) fast_frame(n,b)
#else
#define PLAY(n,b) (n).frame_run(b)
#endif
#include <vector>
#include <map>
static void digest(const Nes&n,u8*o){ memcpy(o,n.ram+0x400,200); static const u8 z[]={0x17,0x18,0x19,0x1A,0x62,0x64,0x68,0x70,0x71,0x73,0x74,0x75,0xB1,0xB2,0xBF,0xC0,0xD8,0xD9,0xDA,0xDB}; for(size_t i=0;i<sizeof z;i++) o[200+i]=n.ram[z[i]]; memcpy(o+230,n.ram+0x3F0,14); }
static Nes q; static bool run(const Nes&p,const u8*in,int d,u8*o){ q=p; q.fs+=d; q.set_ev(); q.viol=0; memset(o,0,256); for(int i=0;i<12;i++){ PLAY(q,in[i]); if(q.viol&~V_LATEOAM) return false; } digest(q,o); return true; }
int main(int c,char**v){ if(c<9||!load_rom(v[1])) return 1; game_init(); Nes::findwaits(); FILE*f=fopen(v[2],"rb"); std::vector<u8> in; { int b; while((b=fgetc(f))!=EOF) in.push_back(b); } long A=atol(v[3]),E=std::min(atol(v[4]),(long)in.size()-12); int own=atoi(v[6]),cap=3*atoi(v[7]),list=atoi(v[8]);
  const int op=getenv("PAR")?atoi(getenv("PAR")):0; Nes::brq=own; Nes::parx=op; static Nes n,p; n.power(0,atoi(v[5])); long crit=0; std::map<int,long> H; std::map<int,std::map<int,long>> L; long by[4]={0};
  for(long k=0;k<E;k++){ p=n; u32 l0=n.lag_n; n.frame_run(in[k]); if(k<A||n.ram[0xC0]!=4) continue; if(n.lag_n==l0&&n.slack>=60) continue; crit++; u8 r[256],o[256]; Nes::brq=own; Nes::parx=op; int w=cap,at=-1; if(!run(p,&in[k],0,r)) w=-1; else for(int t=0;t<4&&w>=0;t++){ Nes::brq=(t&1)^own; Nes::parx=t>>1; if(!run(p,&in[k],0,o)||memcmp(o,r,256)){ w=-1; at=t; break; } for(int d=1;d<=w;d++){ bool bad=false; for(int s=-1;s<=1&&!bad;s+=2) if(!run(p,&in[k],s*d,o)||memcmp(o,r,256)) bad=true; if(bad){ w=d-1; at=t; break; } } }
    if(getenv("EACH")){ int mm[4][2]; u8 z0[4][256]; for(int t=0;t<4;t++){ Nes::brq=(t&1)^own; Nes::parx=t>>1; run(p,&in[k],0,z0[t]); static Nes e[4]; e[t]=q; for(int s=0;s<2;s++){ int d=1; while(d<=cap&&run(p,&in[k],s?-d:d,o)&&!memcmp(o,r,256)) d++; mm[t][s]=d-1; } if(t==3) printf("each %ld lv %d | later/earlier in dots: rule1par0 %d %d rule0par0 %d %d rule1par1 %d %d rule0par1 %d %d | after 12 pictures: stack or interrupts differ rule %d, clock differs parity %d\n",k,n.ram[0x64],mm[0][0],mm[0][1],mm[1][0],mm[1][1],mm[2][0],mm[2][1],mm[3][0],mm[3][1],memcmp(e[0].ram+0x100,e[1].ram+0x100,256)!=0||e[0].cyc!=e[1].cyc,e[0].cyc!=e[2].cyc); } }
    Nes::brq=own; Nes::parx=op; int m=w<0?-1:w/3; H[m]++; int lv=n.ram[0x64]; L[lv][m]++; if(at>=0) by[at]++; if(m<list) printf("margin %d picture %ld level %d interrupted at %04X, worst case: rule %d parity %d\n",m,k,lv,n.lag_pc,(at&1)^own,at>>1); if(crit%20000==0){ fprintf(stderr,"picture %ld, %ld critical, smallest %d\n",k,crit,H.begin()->first); } }
  printf("%ld critical pictures; margin in whole cycles (stopped at %d): pictures\n",crit,cap/3); for(auto&h:H) printf(" %d:%ld",h.first,h.second); printf("\nsmallest by level:"); for(auto&l:L) if(l.second.begin()->first<cap/3) printf(" %d:%d",l.first,l.second.begin()->first); puts(""); }
