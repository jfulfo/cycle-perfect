// chk STARTS LEVEL MOVIE...: is it a real event? Points added in the seven frames from the energizer's frame on, exact emulator, 12 natural starts: 250 or more = a ghost stands on the energizer and is eaten with it (something can be lost); 50 = no ghost there, no glitch possible
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vector>
#include <map>
#include <string>
#include "play.h"
#include "conv.h"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); int o_msize(void); void o_ref(int lev,const u8*in,int n,u8*r); void o_from(const void*start,const u8*in,int n,const u8*ref,int*t,int*pts,int*same,int*s0); }
int main(int c,char**v){ setbuf(stdout,0); o_init(); int L=atoi(v[2]); std::vector<std::vector<u8>> A; FILE*f=fopen(v[1],"rb"); int hd[4]; std::vector<u8> m(o_msize()); while(fread(hd,4,4,f)==4&&fread(&m[0],m.size(),1,f)==1) if(hd[0]==L) A.push_back(m); fclose(f); int real=0,all=0;
 for(int a=3;a<c;a++){ const char*q=strstr(v[a],"_n"); if(!q) continue; int n=atoi(q+2); G g; static u8 in[400000]; if(o_seed(v[a],L,&g,in,400000)<0){ printf("no seed %s\n",v[a]); continue; } u8 ref[11]; o_ref(L,in,n,ref); std::map<int,int> P; std::string t; for(int i=0;i<12&&i<(int)A.size();i++){ int T,p,s,s0; o_from(&A[i][0],in,n,ref,&T,&p,&s,&s0); P[p]++; t+=" "+std::to_string(T); } all++; bool r=false; for(auto&z:P) if(z.first>=250) r=true; real+=r; const char*b=strrchr(v[a],'/'); printf("%s %s points",r?"GHOST ON IT":"no ghost   ",b?b+1:v[a]); for(auto&z:P) printf(" %dx%d",z.first,z.second); printf(" T%s\n",t.c_str()); }
 printf("%d of %d with a ghost on the energizer\n",real,all); }
