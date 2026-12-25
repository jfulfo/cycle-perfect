// Cuts a movie into segments for NesLean/Pack.lean.  usage: pack ROM MOVIE A E STEP K OUTDIR [FILL ALIGN(0..2) RULE PAR VBL]
// A, E: frames at which the loop starts and ends. Writes prg.bin, snaps.bin, inpNN.bin, meta.txt into OUTDIR (keep it out of git: ROM data)
#include "nes.hpp"
#include <vector>
#include <map>
#include <string>
typedef std::vector<u8> V; static void save(std::string p,const V&v){ FILE*f=fopen(p.c_str(),"wb"); if(!f||fwrite(v.data(),1,v.size(),f)!=v.size()) exit(2); fclose(f); }
static void le4(V&o,size_t at,u32 x){ for(int i=0;i<4;i++) o[at+i]=x>>(8*i); }
int main(int c,char**v){ if(c<8||!load_rom(v[1])) return 1; FILE*f=fopen(v[2],"rb"); if(!f) return 1; long A=atol(v[3]),E=atol(v[4]),S=atol(v[5]),K=atol(v[6]); std::string D=v[7]; int fill=c>8?atoi(v[8]):0,al=c>9?atoi(v[9]):1; Nes::brq=c>10?atoi(v[10]):0; Nes::parx=c>11?atoi(v[11]):0; int vb=c>12?atoi(v[12]):0;
  V in(E); if(fread(in.data(),1,E,f)!=(size_t)E) return 1; std::vector<long> B; for(long k=0;k<A;k+=S) B.push_back(k); long a=B.size(); for(long k=A;k<E;k+=S) B.push_back(k); long N=B.size(); B.push_back(E); save(D+"/prg.bin",V(PRG,PRG+0x8000));
  std::map<u8,int> ix; V tab(32,0); for(u8 x:in) if(!ix.count(x)){ int n=ix.size(); if(n>=32){ puts("more than 32 button bytes"); return 3; } ix[x]=n; tab[n]=x; }
  for(long p=0;p*K<N;p++){ V o(tab); o.resize(32+4*(K+1)); for(long j=0;j<K;j++){ le4(o,32+4*j,o.size()); long s=p*K+j; if(s<N) for(long k=B[s];k<B[s+1];){ long n=1; while(k+n<B[s+1]&&in[k+n]==in[k]&&n<263) n++; u8 h=ix[in[k]]<<3; if(n<8) o.push_back(h|(n-1)); else { o.push_back(h|7); o.push_back(n-8); } k+=n; } } le4(o,32+4*K,o.size()); char t[32]; sprintf(t,"/inp%02ld.bin",p); save(D+t,o); }
  static Nes n; n.power(fill,(u8)(al-1)); n.vbl=vb; V sn; long k=0; for(long s=0;s<N;s++){ while(k<B[s]){ n.pad=in[k++]; n.boundary=0; while(!n.boundary){ n.one(); if(!n.boundary) n.skipidle(); } }
    u8 age=n.nmi_at==NEVER?0:n.cyc-n.nmi_at>3?3:n.cyc-n.nmi_at; u32 pos=(u32)(3*n.cyc+1-n.fs); u8 h[]={n.a,n.x,n.y,n.s,n.p,n.early,(u8)((n.cyc^Nes::parx)&1),n.odd,n.vbl,age,n.ctrl,n.mask,n.oamaddr,n.w,n.fx,n.mctl,n.mchr0,n.mchr1,n.mprg,n.msh,n.mcnt,n.strobe,n.sh1,n.sh2,n.pad,(u8)n.pc,(u8)(n.pc>>8),(u8)n.t,(u8)(n.t>>8),0,0,(u8)pos,(u8)(pos>>8),(u8)(pos>>16),(u8)(pos>>24)};
    sn.insert(sn.end(),h,h+sizeof h); sn.insert(sn.end(),n.ram,n.ram+2048); sn.insert(sn.end(),n.vram,n.vram+2048); sn.insert(sn.end(),n.pal,n.pal+32); sn.insert(sn.end(),n.oam,n.oam+256); }
  save(D+"/snaps.bin",sn); f=fopen((D+"/meta.txt").c_str(),"w"); fprintf(f,"%ld %ld %ld %d %d %d %d %d\n",a,N-a,K,fill,al,Nes::brq,Nes::parx,vb); fclose(f); printf("%ld segments of the prefix, %ld of the loop, %ld files\n",a,N-a,(N+K-1)/K); }
