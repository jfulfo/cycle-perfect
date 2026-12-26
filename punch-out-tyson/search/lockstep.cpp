// Two bells side by side: does a cell that an earlier fight leaves behind ever change anything? Pairs (state from our bell, state from the same bell with other values in the left-over cells) are
// searched completely in the relaxed model: every button, all luck, both ways of the free countdown, 1:30 at any picture - as in tools/clos2.cpp. A pair is dropped when the two compared states are equal.
// Reported: any difference in what happens (luck used, damage, falls, end of the round), and hits on Tyson or Mac while the pair is still different, with the cells. Ends when no pair is left.
// Not in it: what happens inside a count, if one can begin while a pair is still different (then "hits while different" is not 0). usage: lockstep start.bin MAXPAIRS cell=value,cell=value,... [another filling]...   (hex)
#include "../src/canon.hpp"
#include <map>
#include <set>
#include <string>
#include <vector>
#include <unordered_set>
static void setclock(u8*r,int t){ long h=(long)t*1273; int fr=h&255; h>>=8; int sec=h/100; r[0x307]=fr; r[0x306]=h%100; r[0x305]=sec%10; r[0x304]=sec%60/10; r[0x302]=sec/60; r[0x311]=0xC0-sec; }
static void fix(u8*r){ r[0x398]=r[0x399]=0x40; r[0x391]=r[0x392]=0x60; r[0x323]=1; r[0x324]=5; r[0x321]=r[0x322]=0; r[0x397]=0; r[0x390]=1; if(r[0x347]>8) r[0x347]=0xFF; }
struct R{ bool ok,touched; int used,h,g,z; u8 opt[24]; u8 c[2048]; };
int main(int c,char**v){ load_rom(ROMFILE); Rx::init(); static Nes n; n.power(0,0); bell(n,v[1]); static Rx m; m.from(n); u8 l0[1]; for(int i=0;i<3;i++) m.frame(INT[0],l0,0); initkey(m.ram); static u8 TP[2048]; memcpy(TP,m.ram,2048); u8 sp=m.s; fix(TP); size_t mx=atol(v[2]);
  auto run=[&](const u8*b,int ii,u8*lk,int nl,R&o){ m.load(b); m.s=sp; o.ok=m.frame(INT[ii],lk,nl); o.touched=m.touched; o.used=m.usedluck; for(int i=0;i<24;i++) o.opt[i]=i<m.usedluck?m.opt[i]:0; o.h=m.ram[0x398]; o.g=m.ram[0x391]; o.z=m.ram[0]; memcpy(o.c,m.ram,2048); };
  for(int f=3;f<c;f++){ static u8 o0[2048],o1[2048]; m.from(n); for(int i=0;i<3;i++) m.frame(INT[0],l0,0); memcpy(o0,m.ram,2048);
    static Nes q; q=n; for(char*p=strtok(strdup(v[f]),",");p;p=strtok(0,",")){ int a,x; sscanf(p,"%x=%x",&a,&x); q.ram[a]=x; } m.from(q); for(int i=0;i<3;i++) m.frame(INT[0],l0,0); memcpy(o1,m.ram,2048); fix(o0); fix(o1); canon(o0); canon(o1); u8 ka[MAXK],kb[MAXK]; pack(o0,ka); pack(o1,kb);
    std::unordered_set<std::string> seen; std::vector<std::string> A,B; auto mk=[&](int ph,const u8*x,const u8*y){ std::string s(1,(char)ph); s.append((const char*)x,KN); s.append((const char*)y,KN); return s; }; bool eq0=!memcmp(ka,kb,KN); if(!eq0){ A.push_back(mk(0,ka,kb)); seen.insert(A[0]); }
    long merges=0,diff=0,hitu=0,downu=0,pics=0; std::map<std::string,long> bad; std::map<int,long> hc,dc; int L=0; bool cut=false; for(;!A.empty()&&!cut;L++){ B.clear(); for(auto&s:A){ int ph=s[0]; static u8 b0[2048],b1[2048]; const u8*x=(const u8*)s.data()+1,*y=x+KN;
        for(int ev=0;ev<=(ph==0?1:0);ev++){ memcpy(b0,TP,2048); memcpy(b1,TP,2048); unpack(x,b0); unpack(y,b1); fix(b0); fix(b1); if(ev&&!(b0[0x301]==0&&b0[0x300]==1)) continue; int t=ph==0?(ev?1809:900):1900; setclock(b0,t); setclock(b1,t); int NI=1; if(!b0[0x4A]!=!b1[0x4A]) bad["$4A"]++;
          for(int va=0;va<(b0[0x4A]?2:1);va++) for(int ii=0;ii<NI;ii++){ if(b0[0x4A]) b0[0x4A]=b1[0x4A]=va?1:3; u8 lk[24]; int nl=0; while(1){ static R r0,r1; run(b0,ii,lk,nl,r0); u8 l1[24]; memcpy(l1,lk,24); run(b1,ii,l1,nl,r1); pics+=2; if(r0.touched||r1.touched) NI=NINT; int used=r0.used; for(int z=nl;z<used;z++) lk[z]=0;
              const char*w=0; if(r0.ok!=r1.ok) w="model alarm"; else if(r0.used!=r1.used||memcmp(r0.opt,r1.opt,24)) w="luck used"; else if(r0.h!=r1.h) w="damage to Tyson"; else if(r0.g!=r1.g) w="damage to Mac"; else if(r0.z!=r1.z) w="end of the round"; else if(r0.touched!=r1.touched) w="buttons read"; if(w){ diff++; bad[w]++; }
              else if(r0.ok&&r0.z==1){ bool hit=r0.h<0x40,gh=r0.g<0x60; auto fin=[&](u8*q){ fix(q); canon(q); if(q[0x4A]) q[0x4A]=3; }; fin(r0.c); fin(r1.c); pack(r0.c,ka); pack(r1.c,kb); if(!memcmp(ka,kb,KN)) merges++; else { for(int a:KEY) if(r0.c[a]!=r1.c[a]){ if(hit) hc[a]++; if(gh) dc[a]++; } hitu+=hit; downu+=gh; std::string e=mk(ph|ev,ka,kb); if(seen.insert(e).second) B.push_back(e); } }
              int z=used-1; while(z>=0&&lk[z]+1>=r0.opt[z]) z--; if(z<0) break; lk[z]++; nl=z+1; } } } if(seen.size()>mx){ cut=true; break; } } A.swap(B); }
    std::set<int> left; if(cut) for(auto&s:A){ static u8 b0[2048],b1[2048]; memcpy(b0,TP,2048); memcpy(b1,TP,2048); unpack((const u8*)s.data()+1,b0); unpack((const u8*)s.data()+1+KN,b1); for(int a:KEY) if(b0[a]!=b1[a]) left.insert(a); }
    printf("%s\n  %s after %d layers: %zu different pairs, %ld merges, %ld pictures; DIFFERENT EVENTS %ld",v[f],cut?"CUT":eq0?"equal after the 3 fixed pictures":"ALL MERGED",L,seen.size(),merges,pics,diff); for(auto&b:bad) printf(" [%s %ld]",b.first.c_str(),b.second); printf("; hits on Tyson while different %ld",hitu); for(auto&h:hc) printf(" %03X",h.first); printf("; on Mac %ld",downu); for(auto&h:dc) printf(" %03X",h.first); if(cut){ printf("; cells still different:"); for(int a:left) printf(" %03X",a); } puts(""); fflush(stdout); } }
