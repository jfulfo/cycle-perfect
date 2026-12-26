// Kernels; the host puts #defines (KN, W, CANONM ...) and core.h in front.
struct Item { u32 st, in; u64 lk; };              // state, intent | number of given decisions << 8, the decisions (3 bits each)
struct Cst { u16 key[256]; Pad pad[32]; u32 tmpl[512]; u64 masks; };
struct Res { u64 h; u32 used, eights, flags, ins; };
INL u64 hk(const u64*k){ u64 h=0x9E3779B97F4A7C15ull; for(int i=0;i<W;i++){ h^=k[i]; h*=0xff51afd7ed558ccdull; h^=h>>32; } h*=0xc4ceb9fe1a85ec53ull; h^=h>>29; return h?h:1; }
INL void canon(u8*r){ // ref/canon.hpp
#ifdef MASKS
  return; // the places that do not matter are cleared in pack()
#endif
  if(r[0x301]||r[0]!=1) return; const int CANON=CANONM;
  if((CANON&1)&&r[0x50]==0x01&&r[0x51]<0x80&&r[0x53]>=0x07){ r[0x52]=0x1E; r[0x53]=0x16; r[0x15]=0xB0; r[0x56]=r[0x59]=r[0x5B]=0; r[0x7D]=r[0x7E]=r[0x7F]=0; }
  if(CANON&4){ r[0xB0]=0x87; r[0xB1]=0xB6; r[0x70]=0x58; r[0x71]=0; }
  int A=r[0x50]&0x7F; bool dodge=(A>=3&&A<=8)||A==0x0E;
  if((CANON&16)&&!dodge&&A<0x40&&A!=0x0D) r[0x56]=0;
  if((CANON&32)&&!dodge&&A<0x40) r[0x6A]=0;
  if(CANON&64){ r[0x3B0]=r[0x3B1]=0; }
  if((CANON&256)&&r[0x90]>=0x80){ r[0x92]=r[0x93]=r[0x94]=r[0x95]=r[0x96]=r[0x9A]=0; }
  if(CANON&512) r[0xBD]=0;
  if((CANON&1024)&&(r[0x50]>=0x80||r[0x55]<0x9E)) r[0x7D]=r[0x7E]=r[0x7F]=0;
  if((CANON&2048)&&r[0x50]>=0x80){ r[0x52]=r[0x53]=r[0x54]=r[0x55]=0; }
  if((CANON&128)&&r[0x90]!=0x01&&r[0x90]!=0x81){ r[0x4FE]=0; r[0x4FF]&=0x7F; }
  if(CANON&8){ if(r[0x90]!=1) r[0x99]=0; } }
// a state: byte 0 pictures the clock has been standing, then the key, then zeros up to W*8
INL void load(u8*R,const u64*q,const Cst*c){ u32*w=(u32*)R; for(int i=0;i<512;i++) w[i]=c->tmpl[i]; u64 z=q[0]>>8; int left=7; const u64*p=q+1; for(int i=0;i<KN;i++){ if(!left){ z=*p++; left=8; } R[c->key[i]]=(u8)z; z>>=8; left--; } }
INL void pack(const u8*R,u32 b0,u64*k,const Cst*c){ u64 z=b0; int n=1,j=0; for(int i=0;i<KN;i++){ z|=(u64)R[c->key[i]]<<(8*n); if(++n==8){ k[j++]=z; z=0; n=0; } } if(n) k[j++]=z; for(;j<W;j++) k[j]=0;
#ifdef MASKS
  const u64*a=(const u64*)c->masks+(size_t)R[0x50]*W,*b=(const u64*)c->masks+(size_t)(256+R[0x90])*W; for(int i=0;i<W;i++) k[i]&=a[i]&b[i];
#endif
}
// test: every item, the hash of its key with byte 0 = 0
extern "C" __global__ void test_(const u64*P,const Item*I,Res*O,u32 i0,u32 n,const Cst*c,const Dec*D,const u8*ROM,u32 s0,u32 bank){ u32 i=i0+blockIdx.x*blockDim.x+threadIdx.x; if(i>=n) return; u32 rw[512]; u8*R=(u8*)rw; const Item it=I[i]; load(R,P+(size_t)it.st*W,c); Run o; const Pad pd=c->pad[it.in&255]; frame(R,D,ROM,s0,bank,pd,it.lk,it.in>>8,o); Res r; r.used=o.used; r.eights=o.eights; r.ins=o.ins; r.flags=o.odd|(o.touched?256:0); canon(R); u64 k[W]; pack(R,0,k,c); r.h=hk(k); O[i]=r; }
