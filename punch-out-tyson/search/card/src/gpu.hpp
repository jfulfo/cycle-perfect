// A small wrapper for the graphics card: libcuda and NVRTC through dlopen, no CUDA toolkit needed. Every launch is timed; before each launch the temperature is read and above 83 degrees the program stops.
#pragma once
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <string>
#include <vector>
#include <chrono>
#include "nvrtc.h"
typedef uint64_t Dptr;
struct Gpu {
  void*cu,*rt,*ml; int dev=0; void*ctx=0,*mod=0; double last=0,maxlaunch=0; size_t used=0,maxmem=(size_t)6000<<20; int maxtemp=0; void*mldev=0;
  int(*cuInit)(unsigned),(*cuDeviceGet)(int*,int),(*cuCtxCreate)(void**,unsigned,int),(*cuModuleLoadData)(void**,const void*),(*cuModuleGetFunction)(void**,void*,const char*),(*cuMemAlloc)(Dptr*,size_t),(*cuMemFree)(Dptr),(*cuMemcpyHtoD)(Dptr,const void*,size_t),(*cuMemcpyDtoH)(void*,Dptr,size_t),(*cuMemsetD8)(Dptr,unsigned char,size_t),(*cuLaunchKernel)(void*,unsigned,unsigned,unsigned,unsigned,unsigned,unsigned,unsigned,void*,void**,void**),(*cuCtxSynchronize)(),(*cuFuncGetAttribute)(int*,int,void*),(*cuGetErrorName)(int,const char**),(*cuModuleUnload)(void*);
  int(*nvmlDeviceGetTemperature)(void*,int,unsigned*);
  static double now(){ return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
  void ck(int e,const char*w){ if(e){ const char*s="?"; cuGetErrorName(e,&s); printf("card: %s: %s (%d)\n",w,s,e); exit(5); } }
  template<class F> void sym(void*h,F&f,const char*n){ f=(F)dlsym(h,n); if(!f){ printf("missing %s\n",n); exit(5); } }
  static void*lib(const char*p,int fl=RTLD_NOW){ void*h=dlopen(p,fl); if(!h){ printf("%s\n",dlerror()); exit(5); } return h; }
  std::string nv(const char*f){ const char*d=getenv("NVRTC"); return std::string(d?d:"nvrtc")+"/lib/"+f; } // NVRTC: folder with include/nvrtc.h and lib/libnvrtc.so.13 (from NVIDIA, not included)
  Gpu(){ cu=lib("/usr/lib/wsl/lib/libcuda.so.1"); sym(cu,cuInit,"cuInit"); sym(cu,cuDeviceGet,"cuDeviceGet"); sym(cu,cuCtxCreate,"cuCtxCreate_v2"); sym(cu,cuModuleLoadData,"cuModuleLoadData"); sym(cu,cuModuleGetFunction,"cuModuleGetFunction"); sym(cu,cuMemAlloc,"cuMemAlloc_v2"); sym(cu,cuMemFree,"cuMemFree_v2"); sym(cu,cuMemcpyHtoD,"cuMemcpyHtoD_v2"); sym(cu,cuMemcpyDtoH,"cuMemcpyDtoH_v2"); sym(cu,cuMemsetD8,"cuMemsetD8_v2"); sym(cu,cuLaunchKernel,"cuLaunchKernel"); sym(cu,cuCtxSynchronize,"cuCtxSynchronize"); sym(cu,cuFuncGetAttribute,"cuFuncGetAttribute"); sym(cu,cuGetErrorName,"cuGetErrorName"); sym(cu,cuModuleUnload,"cuModuleUnload");
    ck(cuInit(0),"init"); ck(cuDeviceGet(&dev,0),"device"); ck(cuCtxCreate(&ctx,4,dev),"context"); // 4: the processor sleeps while it waits
    ml=lib("/usr/lib/wsl/lib/libnvidia-ml.so.1"); int(*i)(); int(*g)(unsigned,void**); sym(ml,i,"nvmlInit_v2"); sym(ml,g,"nvmlDeviceGetHandleByIndex_v2"); sym(ml,nvmlDeviceGetTemperature,"nvmlDeviceGetTemperature"); if(i()||g(0,&mldev)){ puts("cannot read the temperature"); exit(5); } }
  int temp(){ unsigned t=0; if(nvmlDeviceGetTemperature(mldev,0,&t)){ puts("cannot read the temperature"); exit(5); } if((int)t>maxtemp) maxtemp=t; return t; }
  void build(const std::string&src,std::vector<std::string> opt){ void*h=lib(nv("libnvrtc-builtins.so.13.5").c_str(),RTLD_NOW|RTLD_GLOBAL); (void)h; rt=lib(nv("libnvrtc.so.13").c_str());
    decltype(&nvrtcCreateProgram) cr; decltype(&nvrtcCompileProgram) co; decltype(&nvrtcGetProgramLogSize) ls; decltype(&nvrtcGetProgramLog) lg; decltype(&nvrtcGetCUBINSize) bs; decltype(&nvrtcGetCUBIN) bi; sym(rt,cr,"nvrtcCreateProgram"); sym(rt,co,"nvrtcCompileProgram"); sym(rt,ls,"nvrtcGetProgramLogSize"); sym(rt,lg,"nvrtcGetProgramLog"); sym(rt,bs,"nvrtcGetCUBINSize"); sym(rt,bi,"nvrtcGetCUBIN");
    opt.push_back("--gpu-architecture=sm_89"); opt.push_back("--device-as-default-execution-space"); std::vector<const char*> o; for(auto&s:opt) o.push_back(s.c_str()); nvrtcProgram p; cr(&p,src.c_str(),"k.cu",0,0,0); double t=now(); int e=co(p,o.size(),o.data()); size_t n; ls(p,&n); std::string l(n,0); lg(p,&l[0]); if(e||n>1) printf("%.6000s\n",l.c_str()); if(e) exit(6);
    bs(p,&n); std::vector<char> b(n); bi(p,b.data()); ck(cuModuleLoadData(&mod,b.data()),"load"); printf("compiled in %.1f s, %zu bytes\n",now()-t,n); }
  void*fn(const char*n){ void*f; ck(cuModuleGetFunction(&f,mod,n),n); int a,b,c,d; cuFuncGetAttribute(&a,4,f); cuFuncGetAttribute(&b,3,f); cuFuncGetAttribute(&c,0,f); cuFuncGetAttribute(&d,1,f); printf("%s: %d registers, %d bytes of local memory, %d shared, up to %d threads a block\n",n,a,b,d,c); return f; }
  Dptr alloc(size_t n){ used+=n; if(used>maxmem){ puts("more memory asked for than allowed"); exit(5); } Dptr p; ck(cuMemAlloc(&p,n),"memory"); return p; }
  void put(Dptr d,const void*p,size_t n){ ck(cuMemcpyHtoD(d,p,n),"copy to"); } void get(void*p,Dptr d,size_t n){ ck(cuMemcpyDtoH(p,d,n),"copy from"); } void zero(Dptr d,size_t n){ ck(cuMemsetD8(d,0,n),"clear"); }
  // without waiting: launches queue up on the card, each one short; call wait() after a group
  template<class...A> void queue(void*f,int blocks,int threads,A...a){ void*ps[]={(void*)&a...}; ck(cuLaunchKernel(f,blocks,1,1,threads,1,1,0,0,ps,0),"launch"); }
  void wait(){ ck(cuCtxSynchronize(),"run"); } void coolcheck(){ if(temp()>83){ printf("card at %d degrees: stopped\n",temp()); exit(7); } }
  template<class...A> double run(void*f,int blocks,int threads,A...a){ if(temp()>83){ printf("card at %d degrees: stopped\n",temp()); exit(7); } void*ps[]={(void*)&a...}; double t=now(); ck(cuLaunchKernel(f,blocks,1,1,threads,1,1,0,0,ps,0),"launch"); ck(cuCtxSynchronize(),"run"); last=now()-t; if(last>maxlaunch) maxlaunch=last; return last; }
};
// The kernel sources are part of the program (built from the project folder).
// gave kernel and program different layouts of Prm; the lead bound was lost without a word and later a kernel hung.
#define EMBED(n,f) asm(".pushsection .rodata\n.globl emb_" #n "\nemb_" #n ":\n.incbin \"" f "\"\n.byte 0\n.popsection\n"); extern "C" const char emb_##n[];
EMBED(core,"src/core.h") EMBED(kernels,"src/kernels.cu") EMBED(live,"src/live.cu")
static std::string slurp(const char*fn){ if(!strcmp(fn,"src/core.h")) return emb_core; if(!strcmp(fn,"src/kernels.cu")) return emb_kernels; if(!strcmp(fn,"src/live.cu")) return emb_live; FILE*f=fopen(fn,"rb"); if(!f){ printf("cannot read %s\n",fn); exit(1); } std::string s; char b[65536]; size_t n; while((n=fread(b,1,sizeof b,f))) s.append(b,n); fclose(f); return s; }
