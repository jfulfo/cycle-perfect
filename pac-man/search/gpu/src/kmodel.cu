// kernels for modelgpu.cpp; play.h is put in front
struct Out { int n,dead; };
// one play each, final state kept: for the comparison
extern "C" __global__ void check(const Tab*T,const S*st,int ns,S*fin,Out*out,u32 seed,int frames){ int i=blockIdx.x*blockDim.x+threadIdx.x; S s=st[i%ns]; u32 r=(seed+i*2654435761u)|1; int gr=rnd(r)&15,d=2,f=0,dead=0; Ev e; for(;f<frames;f++){ if(f%4==0) d=policy(s,T,d,gr,r); if(step(s,T,d,e)){ f++; dead=1; break; } } fin[i]=s; out[i].n=f; out[i].dead=dead; }
// plays one after another for `frames` steps: for the speed
extern "C" __global__ void speed(const Tab*T,const S*st,int ns,u64*tot,u32 seed,int frames,int len){ int i=blockIdx.x*blockDim.x+threadIdx.x; u32 r=0; S s; int gr=0,d=2,n=len,k=0,x=0; Ev e; for(int f=0;f<frames;f++){ if(f%4==0){ if(n>=len){ s=st[(i+k)%ns]; r=(seed+i*2654435761u+k*40503u)|1; gr=rnd(r)&15; d=2; n=0; k++; } d=policy(s,T,d,gr,r); } if(n<len){ n++; x+=1; if(step(s,T,d,e)) n=len; } } u32 h=s.px*31+s.py; atomicAdd(&tot[0],(u64)x); atomicAdd(&tot[1],(u64)k); atomicAdd(&tot[2],(u64)h); }
