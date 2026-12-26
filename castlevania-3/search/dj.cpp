// BUTTONS ONLY: earliest-arrival search (wave front) with random short moves. goal: crash PC 0000 from 82:BD26
// dj rom seed secs maxframes tag file@frames...   env PEN (frames per use), MAXC (cells)
#include "nes.hpp"
#include "nesfast.hpp"
#include <map>
#include <unordered_map>
#include <vector>
#include <string>
#include <queue>
#include <chrono>
#include <cstdlib>
#include <algorithm>
using namespace std; static u64 R; static u32 rnd(){ R^=R<<13; R^=R>>7; R^=R<<17; return (u32)(R>>16); }
struct Nd{ int par; vector<u8> in; }; struct C{ Nes n; int nd,f,uses,ver; };
int main(int c,char**v){ load_rom(v[1]); R=88172645463325252ull^(atoi(v[2])*0x9E3779B97F4A7C15ull); for(int i=0;i<9;i++) rnd(); double T=atof(v[3]); int mx=atoi(v[4]); const char*tag=v[5]; int PEN=getenv("PEN")?atoi(getenv("PEN")):40; size_t MAXC=getenv("MAXC")?atoi(getenv("MAXC")):120000; vector<Nd> nd; unordered_map<u64,C*> A; map<int,int> first; map<int,int> ncell; map<string,int> why; static C w; int hits=0;
 auto dump=[&](int k,string fn){ vector<int> ch; for(;k>=0;k=nd[k].par) ch.push_back(k); FILE*g=fopen(fn.c_str(),"wb"); size_t z=0; for(int i=ch.size()-1;i>=0;i--) for(u8 x:nd[ch[i]].in){ fputc(x,g); fputc(0,g); z++; } fclose(g); return z; };
 auto good=[](u8*m){ int g=0; for(int i=0x0D;i<0x13;i++) if(m[0x54E + i]>=0x90&&m[0x54E + i]<=0x92&&m[0x645 + i]>=0x40) g++; return g; };
 auto grp=[&](u8*m){ return m[0x34]<<16|(m[0x57]<<8)|(m[0x56]&0x80)|(good(m)?1:0); };
 auto key=[&](u8*m){ int st=m[0x565]&0x7F; bool stair=st>=0x12&&st<=0x16; int cls=st<=5?0:stair?1:st==0x0C||st==6||st==8?2:3+(st>>3); u64 k=m[0x34]; int cam=m[0x57]<<8|m[0x56]; if(stair&&m[0x34]==2) k=k<<34|(u64)((cam+m[0x438])&0xFFFF)<<8|m[0x41C]|1ull<<33|(u64)(st==0x14)<<32; else { k=k<<12|(cam>>4); k=k<<4|m[0x438]>>4; k=k<<5|m[0x41C]>>3; k=k<<5|cls; k=k<<2|min(3,good(m)); k=k<<1|(m[0x56]<4&&m[0x34]!=2); k=k<<1|(m[0x3B]&1); } k=k<<1|(m[0x3B]&1); return k; };
 typedef pair<int,pair<u64,int>> Q; priority_queue<Q,vector<Q>,greater<Q>> pq;
 auto add=[&](int par,vector<u8>&in)->int{ u8*m=w.n.ram; if(m[0x2A]!=3&&m[0x2A]!=5) return par; if(m[0x34]==1||(m[0x34]==0&&m[0x57]<8)) return par; u64 k=key(m); auto it=A.find(k); if(it!=A.end()&&it->second->f<=w.f) return par; if(it==A.end()&&A.size()>=MAXC) return par; nd.push_back({par,in}); int id=nd.size()-1; C*o; if(it!=A.end()){ o=it->second; int u=o->uses/2,ve=o->ver; *o=w; o->nd=id; o->uses=u; o->ver=ve+1; } else { o=new C(w); o->nd=id; o->uses=0; o->ver=0; A[k]=o; } pq.push({o->f+o->uses*PEN+(int)(rnd()%16),{k,o->ver}}); int g=grp(m); ncell[g]++; if(!first[g]||w.f<first[g]){ if(!first[g]||w.f+30<first[g]){ char fn[200]; sprintf(fn,"o/%s_%s_%06X.inp",tag,v[2],g); dump(id,fn); } first[g]=w.f; } in.clear(); return id; };
 for(int i=6;i<c;i++){ string s=v[i]; int L=1<<30; size_t at=s.find('@'); if(at!=string::npos){ L=atoi(s.c_str()+at+1); s=s.substr(0,at); } FILE*f=fopen(s.c_str(),"rb"); if(!f){ printf("no %s\n",s.c_str()); continue; } w.n.power(0); vector<u8> in; int a,b; while((int)in.size()<L&&(a=fgetc(f))!=EOF&&(b=fgetc(f))!=EOF){ nf::frame_run(w.n,a,b); in.push_back(a); } fclose(f); w.n.iod=0; if(w.n.trip){ printf("start trip %s\n",s.c_str()); w.n.trip=0; continue; } w.f=in.size(); nd.push_back({-1,in}); C*o=new C(w); o->nd=nd.size()-1; o->uses=0; o->ver=0; u64 k=~(u64)i; A[k]=o; pq.push({w.f,{k,0}}); }
 auto t0=chrono::steady_clock::now(); long runs=0,fr=0; int top=0;
 while(!pq.empty()&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){ Q q=pq.top(); pq.pop(); C*p=A[q.second.first]; if(p->ver!=q.second.second) continue; top=q.first; p->uses++; pq.push({p->f+p->uses*PEN+(int)(rnd()%16),{q.second.first,p->ver}}); runs++; w=*p; int par=p->nd; u8*m=w.n.ram; vector<u8> in;
  int nm=1+rnd()%4; bool dead=false; int lim=0; for(int q1=0;q1<nm&&!dead;q1++){ static const u8 D[12]={1,2,8,4,9,5,10,6,1,2,8,4}; u8 d=D[rnd()%12]; int st=m[0x565]&0x7F; bool stair=st>=0x12&&st<=0x16; int len=stair&&rnd()%2?1+rnd()%20:4+rnd()%(rnd()%3?24:60); int jp=!stair&&rnd()%3==0?1+rnd()%24:0; static int WHP=getenv("WHP")?atoi(getenv("WHP")):8; int wh=rnd()%WHP==0?rnd()%len:-1; if(rnd()%30==0) d=0; static bool NS=getenv("NOSEL")!=0; static int SR=getenv("SELR")?atoi(getenv("SELR")):150; if(!NS&&rnd()%SR==0){ d=0x20; len=2; jp=0; wh=-1; }
   for(int t=0;t<len;t++){ u8 x=d; if(t<jp) x|=0x80; if(t==wh) x|=0x40; if(d==0x20&&t) x=0; if(m[0x2A]!=3&&m[0x2A]!=5){ if(++lim>400){ dead=true; break; } x=0; t--; } static int HO=getenv("HOLD")?atoi(getenv("HOLD")):0; x|=HO; int pl=m[0x35]; w.n.trip=0; nf::frame_run(w.n,x,0); fr++; w.f++; in.push_back(x);
    if(w.n.trip&~T_MISALIGN){ char e[80]; sprintf(e,"trip %02X pc %04X from %04X room %02X",w.n.trip,w.n.trip_pc,w.n.trip_from,m[0x34]); why[e]++; if(w.n.trip_pc<0x100&&w.n.trip_from==0xBD26){ int k=(m[0x34]<<24|m[0x57]<<16|m[0x22]<<8|m[5]); static map<int,int> bk; if(!bk[k]||w.f<bk[k]){ bk[k]=w.f; hits++; nd.push_back({par,in}); char fn[200]; sprintf(fn,"o/%s_%s_X%08X.inp",tag,v[2],k); size_t z=dump(nd.size()-1,fn); printf("CRASH frame %zu room %02X cam %02X%02X xy %02X %02X st %02X pl %d iod %d 00: %02X %02X %02X %02X %02X %02X %02X %02X 3A %02X 22 %02X %s\n",z,m[0x34],m[0x57],m[0x56],m[0x438],m[0x41C],m[0x565],m[0x3B],w.n.iod,m[0],m[1],m[2],m[3],m[4],m[5],m[6],m[7],m[0x3A],m[0x22],fn); fflush(stdout); } } dead=true; break; }
    if(m[0x18]!=4||m[0x35]!=pl||m[0xBF]||(m[0x2A]!=0x19&&m[0x2A]>0x0B)){ dead=true; break; } if(w.f>mx){ dead=true; break; } }
   if(!dead) par=add(par,in); } }
 printf("END runs %ld frames %ld cells %zu hits %d front %d state %zu bytes\n",runs,fr,A.size(),hits,top,sizeof(C)); for(auto&q:first) printf("R room %02X cam %04X%s first %d cells %d\n",q.first>>16,q.first&0xFF80,(q.first&1)?" CANDLE":" -",q.second,ncell[q.first]); vector<pair<int,string>> o; for(auto&q:why) o.push_back({-q.second,q.first}); sort(o.begin(),o.end()); for(size_t i=0;i<o.size()&&i<25;i++) printf("W %d %s\n",-o[i].first,o[i].second.c_str()); }
