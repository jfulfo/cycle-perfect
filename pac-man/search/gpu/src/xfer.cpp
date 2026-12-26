// The same stick play on other levels: T in the frozen emulator there.  usage: xfer MOVIE(with the level starts) LEVEL,LEVEL.. FROMLEVEL EVENTMOVIE...
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vector>
#include <string>
#include "play.h"
#include "conv.h"
extern "C" { int o_seed(const char*fn,int lev,G*g,u8*in,int max); int o_true(int lev,const u8*in,int n,int best,int*stick,int*ie,int*s0,int*s1,int*past); }
int main(int c,char**v){ o_init(); static G g; static S st; static Tab T; static u8 in[400000],b[400000]; std::vector<int> L; for(char*p=strtok(v[2],",");p;p=strtok(0,",")) L.push_back(atoi(p)); int F=atoi(v[3]); printf("dots  n     "); for(int l:L) printf(" L%-11d",l); puts(""); for(int a=4;a<c;a++){ int n=o_seed(v[a],F,&g,in,400000); if(n<0) continue; const char*q=strstr(v[a],"_L"); q=strstr(q?q:v[a],"_n"); int N=atoi(q+2); std::string out; int dots=0,ft=-1; for(int l:L){ if(o_seed(v[1],l,&g,b,400000)<0||!toS(g,st)){ out+=" no start    "; continue; } mktab(T,g); S s=st; Ev e; int d=0,f=0; for(;f<N&&!d;f++) d=step(s,&T,in[f]&15,e); char x[40]; if(d||!e.en){ sprintf(x," other@%-6d",f); out+=x; continue; } dots=s.dots; int sk,ie,s0,s1,pa,t=o_true(l,in,N,0,&sk,&ie,&s0,&s1,&pa); sprintf(x," %-5d%-7s",t,pa&&!t?"late":s.fruit?"fruit":""); out+=x; ft=s.d4?s.ft:-1; } printf("%-5d %-5d fruit since %-4d%s  %s\n",dots,N,ft,out.c_str(),strrchr(v[a],'/')+1); } }
