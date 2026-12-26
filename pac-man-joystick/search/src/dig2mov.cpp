// dig2mov MOVIE:LEVEL LIST PREFIX: turns lines of begin (frame dots together steps digits), those with together = 1, into start movies PREFIX_i_F.mov; the play is replayed by the rule and checked: same frame of the last ghost, same dots
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <string>
#include <vector>
#include "play.h"
#include "conv.h"
#include "hrule.h"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); void o_save(int lev,const char*fn,const u8*in,int n); }
static u8 J4[4]={4,8,2,1}; static Tab T; static S st;
int main(int c,char**v){ o_init(); std::string mv=v[1]; size_t p=mv.rfind(':'); int L=atoi(mv.c_str()+p+1); mv.resize(p); static G g; static u8 buf[400000]; if(o_seed(mv.c_str(),L,&g,buf,400000)<0||!toS(g,st)) return 1; mktab(T,g); FILE*f=fopen(v[2],"r"); int fr,dots,tg,mx,i=0; char d[200]; while(fscanf(f,"%d %d %d %d %199s%*[^\n]",&fr,&dots,&tg,&mx,d)==5){ if(!tg) continue; S s=st; Hs h; h_init(st,h); std::vector<u8> in; int q=0,eat=0; bool bad=false; for(int z=0;z<fr;z++){ int o[6],k,m=h_opts(s,&T,h,o,k); if(m>1) h_take(h,k,o[d[q++]-'0']); Ev e; in.push_back(J4[h.want]); if(step(s,&T,in.back(),e)) bad=true; if(e.eat) eat=z+1; } for(int z=0;z<4;z++) in.push_back(in.back()); char fn[300]; sprintf(fn,"%s_%d_%d.mov",v[3],i++,fr); o_save(L,fn,&in[0],in.size()); printf("%s: last ghost %d (%d), dots %d (%d), choices %d of %zu%s\n",fn,eat,fr,s.dots,dots,q,strlen(d),bad||eat!=fr||s.dots!=dots?" DOES NOT REPEAT":""); } }
