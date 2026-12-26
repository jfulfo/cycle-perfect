// Is the relaxed model with its merging really a superset? Real fights in the full emulator (from points of the published movie, own random play). For every real picture:
// reduce the state before it (fix, canon, pack: the search's own code), rebuild it, and look for buttons and luck with which the relaxed model reaches the reduced state after it,
// with the same damage. None: a hole. usage: simrel movie seed games len [from-picture to-picture]
#include "../../src/canon.hpp"
#include <set>
#include <map>
#include <string>
static void fix(u8*r){ r[0x398]=r[0x399]=0x40; r[0x391]=r[0x392]=0x60; r[0x323]=1; r[0x324]=5; r[0x321]=r[0x322]=0; r[0x397]=0; r[0x390]=1; if(r[0x347]>8) r[0x347]=0xFF; }
static void setclock(u8*r,int t){ long h=(long)t*1273; int fr=h&255; h>>=8; int sec=h/100; r[0x307]=fr; r[0x306]=h%100; r[0x305]=sec%10; r[0x304]=sec%60/10; r[0x302]=sec/60; r[0x311]=0xC0-sec; }
// canon leaves pictures with a standing clock alone (6 after a face punch); here they are reduced like the others, on both sides
static void can2(u8*r){ u8 x=r[0x301]; r[0x301]=0; canon(r); r[0x301]=x; }
static long v36[256],stand=0,kept=0,counts=0,tired=0; static u64 rs; static u32 rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs>>32; }
int main(int c,char**v){ load_rom(ROMFILE); Rx::init(); std::vector<u8> in; FILE*f=fopen(v[1],"rb"); int ch; while((ch=fgetc(f))!=EOF) in.push_back(ch); rs=atoll(v[2])*0x9E3779B97F4A7C15ull|1; int G=atoi(v[3]),L=atoi(v[4]); int A=c>5?atoi(v[5]):0,B=c>6?atoi(v[6]):99999;
  static Nes n; n.power(0,0); int i=0; while(!(n.ram[4]==0xFF&&n.ram[0]==1&&n.ram[0x300]==1&&n.ram[1]==13)) n.frame_run(in[i++]);
  struct Sn{ Nes n; int i,cf; }; std::vector<Sn*> sn; static Rx m; int cf=0; u8 p[2048]; static u8 TP[2048]; u8 sp=0;
  for(int k=0;;k++){ if(k==3){ memcpy(TP,n.ram,2048); sp=n.s; initkey(TP); fix(TP); m.from(n); } if(k>=3&&k%8==0&&k>=A&&k<=B){ auto*s=new Sn; memcpy((void*)&s->n,(void*)&n,sizeof n); s->i=i; s->cf=cf; sn.push_back(s); } memcpy(p,n.ram,2048); n.frame_run(i<(int)in.size()?in[i]:0); i++; if(memcmp(n.ram+0x306,p+0x306,2)) cf++; if(n.ram[0]!=1) break; }
  long steps=0,skipped=0,bad=0,merged=0,dmgsteps=0,luckmax=0; std::map<std::string,int> why; std::set<u64> done; int ctl=getenv("CTRL")?atoi(getenv("CTRL")):0; if(ctl==1) m.freeguard=false; if(ctl==2) CANON&=~0, CANON|=1<<30; /* controls: 1 without the free guard, 2.. a live cell cleared in the state before */ int ccell=getenv("CELL")?strtol(getenv("CELL"),0,16):-1; printf("%zu starts\n",sn.size());
  for(int g=0;g<G;g++){ Sn*s=sn[rnd()%sn.size()]; memcpy((void*)&n,(void*)&s->n,sizeof n); n.fix(); int t=s->cf,q=s->i; int mode=rnd()%4; u8 hold=0; int hl=0; bool cnt=false; int per=2+rnd()%4; bool spam=rnd()%2; 
    for(int k=0;k<L;k++){ u8 b; if(mode==0||(mode==1&&rnd()%16)) b=q<(int)in.size()?in[q]:0; else { if(hl--<=0){ hl=rnd()%(mode==3?20:6); static const u8 P[]={0,0x80,0x40,0x88,0x48,0x01,0x02,0x04,0x08,0x10,0,0,0x81,0x42,0x05,0x03}; hold=P[rnd()%16]; } b=hold; } if(mode==0&&rnd()%40==0) b^=1<<(rnd()%8); if(cnt) b= (k/per)&1? ((k/per)&2?0x80:0x40):0; else if(spam) b= (k/3)&1? 0: rnd()%8?0x40:0x80; q++;
      memcpy(p,n.ram,2048); u8 s0=n.s; n.frame_run(b); const u8*r=n.ram; if(r[0]!=1) break; int run0=p[0x301]==0&&p[0x300]==1; if(memcmp(r+0x306,p+0x306,2)) t++; if(t>=2400) break;
      if(n.s!=sp||s0!=sp){ skipped++; continue; }
      if(r[5]||p[5]||r[0x398]==0||r[0x391]==0) cnt=true; if(cnt){ skipped++; if(r[0x301]==0&&p[0x301]&&r[0x398]&&r[0x391]){ cnt=false; counts++; } continue; }  // counts: tested apart
      int dT=p[0x398]-r[0x398]; if(r[0x398]>p[0x398]) dT=0; // he recovered
      static u8 a[2048],w[2048]; u8 ka[MAXK],kw[MAXK]; memcpy(a,p,2048); fix(a); can2(a); pack(a,ka); memcpy(w,r,2048); fix(w); can2(w); pack(w,kw);
      std::string id((char*)ka,KN); id.append((char*)kw,KN); id+=(char)dT; steps++; if(p[0xBC]==0) tired++; if(dT) dmgsteps++; if(p[0x36]>=1&&p[0x36]<0x80){ static long*w=v36; w[p[0x36]]++; if(p[0x90]!=1) w[128+p[0x36]]++; if(p[0x90]!=1&&r[0x90]==1) stand++; if((p[0x90]&0x7F)==1&&r[0x36]==p[0x36]) kept++; } { u64 h=1469598103934665603ull; for(char x:id){ h^=(u8)x; h*=1099511628211ull; } if(!done.insert(h).second) continue; } merged++; if(done.size()>8000000) done.clear(); if(ccell>=0) for(int z=0;z<KN;z++) if(KEY[z]==ccell) ka[z]=0;
      static u8 bb[2048]; memcpy(bb,TP,2048); unpack(ka,bb); fix(bb); int tc=t-(run0?1:0); setclock(bb,tc<1800?900:tc>1830?1900:tc); bool ok=false; int best=999; std::string bw; int NI=1;
      for(int ii=0;ii<NI&&!ok;ii++){ u8 lk[24]; int nl=0; long lc=0; while(1){ m.load(bb); m.s=sp; bool k1=m.frame(INT[ii],lk,nl); if(ii==0&&m.touched) NI=NINT; int used=m.usedluck; for(int z=nl;z<used;z++) lk[z]=0; lc++;
          if(k1&&m.ram[0]==1){ int d=0x40-m.ram[0x398]; static u8 e[2048]; memcpy(e,m.ram,2048); fix(e); can2(e); u8 ke[MAXK]; pack(e,ke); int df=(d!=dT)*3; std::string ww; if(d!=dT) ww="dmg "; for(int z=0;z<KN;z++) if(ke[z]!=kw[z]){ df++; char x[40]; sprintf(x,"%03X(%02X/%02X) ",KEY[z],kw[z],ke[z]); if(ww.size()<160) ww+=x; } if(!df){ ok=true; break; } if(df<best){ best=df; bw=ww; } }
          int z=used-1; while(z>=0&&lk[z]+1>=m.opt[z]) z--; if(z<0) break; lk[z]++; nl=z+1; } if(lc>luckmax) luckmax=lc; }
      if(!ok){ bad++; char x[80]; sprintf(x," M%02X T%02X",p[0x50],p[0x90]); std::string z; for(char ch2:bw){ z+=ch2; } if(why[z.substr(0,60)]++==0&&why.size()<=25) printf("HOLE? game %d clock %d pad %02X: M %02X.%02X@%02X T %02X.%02X@%02X real/model: %s\n",g,t,b,p[0x50],p[0x51],p[0x53],p[0x90],p[0x91],p[0x93],bw.c_str()); } } }
  printf("$36 from 01 to 7F before the picture:"); for(int a=1;a<128;a++) if(v36[a]) printf(" %02X x%ld (while he acts %ld)",a,v36[a],v36[128+a]); printf("; he comes to stand in it %ld; he stands and $36 is still there after the picture %ld\n",stand,kept); printf("counts passed %ld, pictures with Mac tired %ld\n",counts,tired); printf("steps %ld (with damage %ld), different reduced steps %ld, skipped (counts, late pictures) %ld, WITHOUT a model step %ld, kinds %zu, most luck branches %ld\n",steps,dmgsteps,merged,skipped,bad,why.size(),luckmax); }
