// straight FROM-SPEED TICKS : best use of gear and pedal on a straight (search over all pedal levels and both gears each tick)
#include "machine.hpp"
#include "car.hpp"
#include <unordered_map>
#include <algorithm>
struct Q{Car c;double y;u32 par;u8 act;};
int main(int n,char**a){ static u16 r1[0x4000],r2[0x4000],m[0x1800]; std::string h=getenv("PPROMS")?getenv("PPROMS"):"roms"; if(!loadRoms(h.c_str(),"poleposa2",r1,r2))return 2; Rules R=rulesFrom(r1); memset(R.curve,0,256);
 FILE*f=fopen("out/g3.ram","rb"); static u8 b[0x3000]; fseek(f,3178L*0x3000,0); if(!fread(b,1,0x3000,f))return 1; for(int i=0;i<0x1800;i++)m[i]=b[2*i]<<8|b[2*i+1];
 int s0=atoi(a[1]),T=atoi(a[2]); size_t CAP=n>3?atoi(a[3]):20000; Car c;c.load(m);c.x=0;c.y=0;c.ang=c.eff=c.old=0; if(s0){for(int t=0;t<3000&&c.spd<s0;t++){c.tick(R,0,7,0,c.spd>4700,false,0,0);c.y&=0x3fffffff;}} Car ref=c; double ry=0; 
 auto adv=[&](Car&q,int acc,bool hi){q.x=0;u32 yb=q.y;q.tick(R,0,acc,0,hi,false,0,0);double d=(q.y-yb)/65536.0;q.y&=0x3fffffff;return d;};
 std::vector<std::vector<std::pair<u32,u8>>> H; std::vector<Q> cur{{c,0,0,0}},nx; 
 for(int t=0;t<T;t++){ ry+=adv(ref,7,ref.spd>4700); std::unordered_map<u32,u32> M; nx.clear(); for(u32 i=0;i<cur.size();i++)for(int g=0;g<2;g++)for(int p=0;p<8;p++){ Q q=cur[i]; q.y+=adv(q.c,p,g); q.par=i;q.act=g*8+p; int sl=q.c.w28-q.c.rpm; u32 k=(u32)(q.c.spd/2)*1024+(u32)(std::max(-255,std::min(255,sl/16))+256); auto it=M.find(k); if(it==M.end()){M[k]=nx.size();nx.push_back(q);} else if(q.y>nx[it->second].y)nx[it->second]=q; }
   auto val=[&](const Q&q){return q.y+0.0032*q.c.spd*60;}; if(nx.size()>CAP){std::nth_element(nx.begin(),nx.begin()+CAP,nx.end(),[&](const Q&u,const Q&v){return val(u)>val(v);});nx.resize(CAP);} H.emplace_back(); for(auto&q:nx)H.back().push_back({q.par,q.act}); cur.swap(nx); }
 int bi=0; double w=0.0032*atof(n>4?a[4]:"100"); for(size_t i=0;i<cur.size();i++)if(cur[i].y+w*cur[i].c.spd>cur[bi].y+w*cur[bi].c.spd)bi=i; printf("from %d, %d ticks: plain full gas %.1f units speed %d; best %.1f units speed %d\n",s0,T,ry,ref.spd,cur[bi].y,cur[bi].c.spd);
 std::string s; u32 i=bi; std::vector<u8> A(T); for(int t=T-1;t>=0;t--){A[t]=H[t][i].second;i=H[t][i].first;} Car q=c; for(int t=0;t<T;t++){int o=q.spd;adv(q,A[t]&7,A[t]>>3);if(t<60)printf("%c%d%+d ",A[t]&8?'H':'L',A[t]&7,q.spd-o);} puts(""); }
