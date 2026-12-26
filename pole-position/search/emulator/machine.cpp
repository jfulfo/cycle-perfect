#include "machine.hpp"
u16 cyc[65536],dabMame[0x800];bool haveMameDab=false;
void initTables(const char*f){ for(int i=0;i<65536;i++)cyc[i]=4; for(auto&e:cyct)for(int i=e.a;i<=e.b;i+=e.st)cyc[i]=e.c;
  if(f){FILE*h=fopen(f,"r"); if(!h){perror(f);exit(2);} std::string s;char b[4096];size_t n;while((n=fread(b,1,4096,h)))s.append(b,n);fclose(h); size_t p=s.find('{');int k=0; while(k<0x800&&(p=s.find("0x",p))!=std::string::npos)dabMame[k++]=strtol(s.c_str()+p,0,16),p+=2; if(k!=0x800){fprintf(stderr,"table?\n");exit(2);} haveMameDab=true;}}
static bool pair(const std::string&d,const char*e,const char*o,u16*r){FILE*a=fopen((d+e).c_str(),"rb"),*b=fopen((d+o).c_str(),"rb"); if(!a||!b){perror((d+e).c_str());return false;} int i=0,x,y; while((x=fgetc(a))!=EOF&&(y=fgetc(b))!=EOF&&i<0x4000)r[i++]=x<<8|y; fclose(a);fclose(b); return i>0;}
bool loadRoms(const char*dir,const char*set,u16*r1,u16*r2){ memset(r1,0,0x8000);memset(r2,0,0x8000); std::string d=dir,s=set;
  if(s=="poleposa2")return pair(d+"/","poleposa1/136014-102.4l","poleposa1/136014-101.3l",r1)&&pair(d+"/","poleposa2/136014-204.4e","poleposa2/136014-203.3e",r2);
  return false;}
