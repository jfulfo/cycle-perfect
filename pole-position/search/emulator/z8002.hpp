// Z8002 interpreter for Pole Position: two CPUs, own ROMs, shared RAM 0x8000-0xAFFF.
// Our own code, hardware behaviour after MAME's z8000.cpp, z8000cpu.h and z8000ops.hxx, BSD-3-Clause; copyright holders Juergen Buchmueller, Ernesto Corvi. License text: LICENSE-MAME.txt.
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64; typedef int8_t s8; typedef int16_t s16; typedef int32_t s32; typedef int64_t s64;
enum{C_=0x80,Z_=0x40,S_=0x20,V_=0x10,D_=8,H_=4};
struct CycT{u16 a,b;int st,c;};
static const CycT cyct[]={
#include "cycles.inc"
};
extern u16 cyc[65536]; extern u16 dabMame[0x800]; extern bool haveMameDab;
void initTables(const char*dabfile);
struct Shared{u16 ram[0x1800];};
struct Cpu{
  u16 r[16]; u16 pc,fcw,psap; bool req,nviEnable; int ic;
  const u16*rom; Shared*sh; int id; bool mameDab; u64 divOver;
  u16 rw(u16 a)const{ if(a<0x8000)return rom[a>>1]; if(a<0xB000)return sh->ram[(a-0x8000)>>1]; return 0; }
  void ww(u16 a,u16 v){ if(a>=0x8000&&a<0xB000)sh->ram[(a-0x8000)>>1]=v; else if(a>=0x6000&&a<0x8000)setNvi(v); else if(a<0x6000)bad("write to ROM",a); }
  u8 rb(u16 a)const{u16 w=rw(a);return a&1?w:w>>8;}
  void wb(u16 a,u8 v){ if(a>=0x8000&&a<0xB000){u16&w=sh->ram[(a-0x8000)>>1]; w=a&1?(w&0xff00)|v:(w&0xff)|v<<8;} else if(a>=0x6000&&a<0x8000)setNvi(v); else if(a<0x6000)bad("byte write to ROM",a); }
  void setNvi(int v){nviEnable=v&1;if(!nviEnable)req=false;}
  u32 rl(u16 a)const{return (u32)rw(a)<<16|rw(a+2);} void wl(u16 a,u32 v){ww(a,v>>16);ww(a+2,v);}
  u8 gb(int n)const{return n&8?r[n&7]:r[n]>>8;} void sb(int n,u8 v){u16&w=r[n&7]; w=n&8?(w&0xff00)|v:(w&0xff)|v<<8;}
  u32 gl(int n)const{return (u32)r[n]<<16|r[n|1];} void sl(int n,u32 v){r[n]=v>>16;r[n|1]=v;}
  [[noreturn]] void bad(const char*s,u32 v)const{fprintf(stderr,"cpu%d pc=%04x: %s %04x\n",id,pc,s,v);exit(3);}
  u16 f16(){u16 v=rw(pc);pc+=2;return v;}
  void nz(bool z,bool s){fcw&=~(Z_|S_); if(z)fcw|=Z_; else if(s)fcw|=S_;}
  static bool par(u8 v){return !(__builtin_popcount(v)&1);}
  // arithmetic
  u8 addb(u8 a,u8 b,int c){int t=a+b+c;u8 x=t; fcw&=~(C_|Z_|S_|V_|D_|H_); if(!x)fcw|=Z_; else if(x&128)fcw|=S_; if(t>255)fcw|=C_; if((a^x)&(b^x)&128)fcw|=V_; if((a&15)+(b&15)+c>15)fcw|=H_; return x;}
  u8 subb(u8 a,u8 b,int c,bool cp=false){int t=a-b-c;u8 x=t; fcw&=~(C_|Z_|S_|V_); if(!x)fcw|=Z_; else if(x&128)fcw|=S_; if(t<0)fcw|=C_; if((a^b)&(a^x)&128)fcw|=V_; if(!cp){fcw=(fcw&~H_)|D_; if((a&15)-(b&15)-c<0)fcw|=H_;} return x;}
  u16 addw(u16 a,u16 b,int c){int t=a+b+c;u16 x=t; fcw&=~(C_|Z_|S_|V_); if(!x)fcw|=Z_; else if(x&0x8000)fcw|=S_; if(t>65535)fcw|=C_; if((a^x)&(b^x)&0x8000)fcw|=V_; return x;}
  u16 subw(u16 a,u16 b,int c){int t=a-b-c;u16 x=t; fcw&=~(C_|Z_|S_|V_); if(!x)fcw|=Z_; else if(x&0x8000)fcw|=S_; if(t<0)fcw|=C_; if((a^b)&(a^x)&0x8000)fcw|=V_; return x;}
  u32 addl(u32 a,u32 b){u64 t=(u64)a+b;u32 x=t; fcw&=~(C_|Z_|S_|V_); if(!x)fcw|=Z_; else if(x>>31)fcw|=S_; if(t>>32)fcw|=C_; if(((a^x)&(b^x))>>31)fcw|=V_; return x;}
  u32 subl(u32 a,u32 b){u32 x=a-b; fcw&=~(C_|Z_|S_|V_); if(!x)fcw|=Z_; else if(x>>31)fcw|=S_; if(a<b)fcw|=C_; if(((a^b)&(a^x))>>31)fcw|=V_; return x;}
  u8 lb(u8 x){nz(!x,x&128); if(par(x))fcw|=V_; else fcw&=~V_; return x;} u16 lw(u16 x){nz(!x,x>>15);return x;}
  bool cc(int c)const{ bool f; bool S=fcw&S_,V=fcw&V_,Z=fcw&Z_,C=fcw&C_;
    switch(c&7){case 0:f=false;break;case 1:f=S!=V;break;case 2:f=Z||S!=V;break;case 3:f=C||Z;break;case 4:f=V;break;case 5:f=S;break;case 6:f=Z;break;default:f=C;} return c&8?!f:f; }
  void push(int sp,u16 v){r[sp]-=2;ww(r[sp],v);} u16 pop(int sp){u16 v=rw(r[sp]);r[sp]+=2;return v;}
  u16 ea(int s){u16 a=f16(); return s?a+r[s]:a;}
  void dab(int n){u8 x=gb(n);bool c=fcw&C_,h=fcw&H_,sub=fcw&D_; u8 y;bool co;
    if(mameDab){u16 v=dabMame[x|c<<8|h<<9|sub<<10]; y=v;co=v>>8&1;}
    else if(!sub){bool lo=h||(x&15)>9,hi=c||x>0x99; y=x+6*lo+0x60*hi;co=hi;}
    else{y=x-6*h-0x60*c;co=c;}
    fcw&=~(C_|Z_|S_); if(!y)fcw|=Z_; else if(y&128)fcw|=S_; if(co)fcw|=C_; sb(n,y);}
  void mult(int d,u16 b){s32 x=(s32)(s16)r[d|1]*(s16)b; fcw&=~(C_|V_); nz(!x,x<0); if(!b)ic+=52; if(x<-0x8000||x>0x7fff)fcw|=C_; sl(d,x);}
  void multl(int d,u32 b){u32 a=gl(d|2);s64 x=(s64)(s32)a*(s32)b; fcw&=~(C_|V_); nz(!x,x<0); if(!b)ic+=252; else ic-=7*__builtin_popcount(a); if(x!=(s32)x)fcw|=C_; sl(d,x>>32);sl(d|2,x);}
  void div(int d,u16 b){u32 a=gl(d);fcw&=~(C_|Z_|S_|V_); if(!b){fcw|=Z_|V_;divOver++;return;} s64 A=(s32)a,B=(s16)b,q=A/B,m=A%B; if(q!=(s16)q){fcw|=V_;divOver++; s64 t=q>>1; if(t==(s16)t){q=t<0?-1:0;nz(!(u16)q,q<0);fcw|=C_;}} else nz(!q,q<0); r[d]=m;r[d|1]=q;}
  void divl(int d,u32 b){u64 a=(u64)gl(d)<<32|gl(d|2);fcw&=~(C_|Z_|S_|V_); if(!b){fcw|=Z_|V_;divOver++;return;} __int128 A=(s64)a;s64 B=(s32)b;s64 q=(s64)(A/B),m=(s64)(A%B); if(q!=(s32)q){fcw|=V_;divOver++; s64 t=q>>1; if(t==(s32)t){q=t<0?-1:0;nz(!(u32)q,q<0);fcw|=C_;}} else nz(!q,q<0); sl(d,m);sl(d|2,q);}
  // shifts: n>0 left, n<0 right
  template<int W>u32 shift(u32 v,int n,bool arith){const u32 M=W==32?0xffffffffu:(1u<<(W&31))-1,T=1u<<(W-1); u32 x=v;bool c=false; bool ov=fcw&V_;
    if(n>0){c=n<=W&&(v>>(W-n)&1); x=n>=W?0:(v<<n)&M; if(arith)ov=(x^v)&T;}
    else if(n<0){int k=-n; if(arith){s64 s=(s64)(s32)(v<<(32-W))>>(32-W); c=s>>(k-1)&1; x=(u32)(s>>k)&M; ov=false;} else{c=k<=W&&(v>>(k-1)&1); x=k>=W?0:v>>k;}}
    else if(arith)ov=false;
    fcw&=~(C_|V_); if(c)fcw|=C_; if(ov)fcw|=V_; nz(!x,x&T); return x;}
  template<int W>u16 rot(u16 v,bool right,bool two,bool thru){const u16 M=W==16?0xffff:0xff,T=1u<<(W-1); u16 x=v; bool c=fcw&C_;
    for(int i=0;i<1+two;i++){ if(!right){bool o=x&T; x=((x<<1)|(thru?c:o))&M; c=o;} else{bool o=x&1; x=(x>>1)|((thru?c:o)?T:0); c=o;} }
    fcw&=~(C_|V_); if(c)fcw|=C_; if((x^v)&T)fcw|=V_; nz(!x,x&T); return x;}
  void nvi(){ u16 f=fcw; push(15,pc);push(15,f);push(15,0xffff); fcw=rw(psap+0x18);pc=rw(psap+0x1a); }
  void run(int n){ic+=n; while(ic>0){ if(req&&(fcw&0x800))nvi(); step(); }}
  void step(){
    u16 op=f16(); ic-=cyc[op]; int s=op>>4&15,d=op&15,hi=op>>8;
    if(hi<0xC0){
      int m=op>>14,o=hi&63;
      if(o<0x0C){ // two-operand arithmetic
        bool w=o&1;
        if(w){u16 b=m==0?(s?rw(r[s]):f16()):m==1?rw(ea(s)):r[s]; u16&D=r[d];
          switch(o>>1){case 0:D=addw(D,b,0);break;case 1:D=subw(D,b,0);break;case 2:D=lw(D|b);break;case 3:D=lw(D&b);break;case 4:D=lw(D^b);break;case 5:subw(D,b,0);break;}}
        else{u8 b=m==0?(s?rb(r[s]):(u8)f16()):m==1?rb(ea(s)):gb(s); u8 D=gb(d);
          switch(o>>1){case 0:sb(d,addb(D,b,0));break;case 1:sb(d,subb(D,b,0));break;case 2:sb(d,lb(D|b));break;case 3:sb(d,lb(D&b));break;case 4:sb(d,lb(D^b));break;case 5:subb(D,b,0,true);break;}}
        return; }
      switch(o){
      case 0x0C:{ if(m==2){u8 v=gb(s); switch(d){case 0:sb(s,lb(~v));return;case 2:{u8 x=-v;fcw&=~(C_|V_);nz(!x,x>>7);if(x)fcw|=C_;if(x==128)fcw|=V_;sb(s,x);return;}case 4:lb(v);return;case 6:fcw&=~S_;if(v&128)fcw|=S_;sb(s,255);return;case 8:sb(s,0);return;case 1:sb(s,fcw);return;case 9:fcw=(fcw&0xff00)|(v&0xfc);return;} bad("op",op);}
        u16 a=m==0?r[s]:ea(s); switch(d){case 0:wb(a,lb(~rb(a)));return;case 1:{u8 b=f16();subb(rb(a),b,0,true);return;}case 2:{u8 x=-rb(a);fcw&=~(C_|V_);nz(!x,x>>7);if(x)fcw|=C_;if(x==128)fcw|=V_;wb(a,x);return;}case 4:lb(rb(a));return;case 5:wb(a,f16());return;case 6:{u8 v=rb(a);fcw&=~S_;if(v&128)fcw|=S_;wb(a,255);return;}case 8:wb(a,0);return;} bad("op",op);}
      case 0x0D:{ if(m==2){u16 v=r[s]; switch(d){case 0:r[s]=lw(~v);return;case 1:fcw|=s<<4;return;case 3:fcw&=~(s<<4);return;case 5:fcw^=s<<4;return;case 7:return;case 2:{u16 x=-v;fcw&=~(C_|V_);nz(!x,x>>15);if(x)fcw|=C_;if(x==0x8000)fcw|=V_;r[s]=x;return;}case 4:lw(v);return;case 6:fcw&=~S_;if(v>>15)fcw|=S_;r[s]=0xffff;return;case 8:r[s]=0;return;} bad("op",op);}
        if(m==0&&d==9){u16 v=f16();push(s,v);return;}
        u16 a=m==0?r[s]:ea(s);
        switch(d){case 0:ww(a,lw(~rw(a)));return;case 1:{u16 b=f16();subw(rw(a),b,0);return;}case 2:{u16 x=-rw(a);fcw&=~(C_|V_);nz(!x,x>>15);if(x)fcw|=C_;if(x==0x8000)fcw|=V_;ww(a,x);return;}case 4:lw(rw(a));return;case 5:ww(a,f16());return;case 6:{u16 v=rw(a);fcw&=~S_;if(v>>15)fcw|=S_;ww(a,0xffff);return;}case 8:ww(a,0);return;} bad("op",op);}
      case 0x10:case 0x12:case 0x14:case 0x16:{u32 b; if(m==0){if(s)b=rl(r[s]);else{b=(u32)f16()<<16;b|=f16();}}else if(m==1)b=rl(ea(s));else b=gl(s);
        if(o==0x10)subl(gl(d),b);else if(o==0x12)sl(d,subl(gl(d),b));else if(o==0x14)sl(d,b);else sl(d,addl(gl(d),b));return;}
      case 0x11:{u32 v=m==0?rl(r[d]):m==1?rl(ea(d)):gl(d); r[s]-=4;wl(r[s],v);return;}
      case 0x13:{u16 v=m==0?rw(r[d]):m==1?rw(ea(d)):r[d]; push(s,v);return;}
      case 0x15:{u16 a=m==1?ea(d):0;u32 v=rl(r[s]);r[s]+=4; if(m==0)wl(r[d],v);else if(m==1)wl(a,v);else sl(d,v);return;}
      case 0x17:{u16 a=m==1?ea(d):0;u16 v=rw(r[s]);r[s]+=2; if(m==0)ww(r[d],v);else if(m==1)ww(a,v);else r[d]=v;return;}
      case 0x18:case 0x1A:{u32 b; if(m==0){if(s)b=rl(r[s]);else{b=(u32)f16()<<16;b|=f16();}}else if(m==1)b=rl(ea(s));else b=gl(s); if(o==0x18)multl(d,b);else divl(d,b);return;}
      case 0x19:case 0x1B:{u16 b=m==0?(s?rw(r[s]):f16()):m==1?rw(ea(s)):r[s]; if(o==0x19)mult(d,b);else div(d,b);return;}
      case 0x1C: if(d==8){u32 v=m==0?rl(r[s]):m==1?rl(ea(s)):gl(s);nz(!v,v>>31);return;}
        if((d==1||d==9)&&m<2){u16 w=f16();int R=w>>8&15,n=(w&15)+1;u16 a=m==0?r[s]:ea(s); for(int i=0;i<n;i++,a+=2,R=(R+1)&15){if(d==1)r[R]=rw(a);else ww(a,r[R]);}return;} bad("op",op);
      case 0x1D: if(m==0){wl(r[s],gl(d));return;} if(m==1){wl(ea(s),gl(d));return;} bad("op",op);
      case 0x1E: if(m==0){if(cc(d))pc=r[s];return;} if(m==1){u16 a=ea(s);if(cc(d))pc=a;return;} if(cc(d))pc=pop(15);return;
      case 0x1F: if(m==0){u16 a=r[s];push(15,pc);pc=a;return;} if(m==1){u16 a=ea(s);push(15,pc);pc=a;return;} bad("op",op);
      case 0x20:sb(d,m==0?(s?rb(r[s]):(u8)f16()):m==1?rb(ea(s)):gb(s));return;
      case 0x21:r[d]=m==0?(s?rw(r[s]):f16()):m==1?rw(ea(s)):r[s];return;
      case 0x22:case 0x23:case 0x24:case 0x25:case 0x26:case 0x27:{bool w=o&1;int k=(o-0x22)>>1;
        if(m==0&&s==0){u16 e=f16();int D=e>>8&15,b=r[d]&(w?15:7); if(w){u16&v=r[D];if(k==0)v&=~(1<<b);else if(k==1)v|=1<<b;else{fcw&=~Z_;if(!(v>>b&1))fcw|=Z_;}}else{u8 v=gb(D);if(k==0)sb(D,v&~(1<<b));else if(k==1)sb(D,v|1<<b);else{fcw&=~Z_;if(!(v>>b&1))fcw|=Z_;}}return;}
        u16 a=m==0?r[s]:m==1?ea(s):0; u16 v=m==2?(w?r[s]:gb(s)):(w?rw(a):rb(a)); int b=d&(w?15:7);
        if(k==2){fcw&=~Z_;if(!(v>>b&1))fcw|=Z_;return;} v=k?v|1<<b:v&~(1<<b); if(m==2){if(w)r[s]=v;else sb(s,v);}else if(w)ww(a,v);else wb(a,v);return;}
      case 0x28:case 0x29:case 0x2A:case 0x2B:{bool w=o&1,dec=o&2;int n=d+1;u16 a=m==0?r[s]:m==1?ea(s):0;u16 C=fcw&(C_|D_|H_);
        if(w){u16 v=m==2?r[s]:rw(a);v=dec?subw(v,n,0):addw(v,n,0);if(m==2)r[s]=v;else ww(a,v);}
        else{u8 v=m==2?gb(s):rb(a);v=dec?subb(v,n,0):addb(v,n,0);if(m==2)sb(s,v);else wb(a,v);} fcw=(fcw&~(C_|D_|H_))|C;return;}
      case 0x2C:{if(m==2){u8 t=gb(s);sb(s,gb(d));sb(d,t);}else{u16 a=m==0?r[s]:ea(s);u8 t=rb(a);wb(a,gb(d));sb(d,t);}return;}
      case 0x2D:{if(m==2){u16 t=r[s];r[s]=r[d];r[d]=t;}else{u16 a=m==0?r[s]:ea(s);u16 t=rw(a);ww(a,r[d]);r[d]=t;}return;}
      case 0x2E: if(m==2){if(cc(d))sb(s,gb(s)|1);return;} wb(m==0?r[s]:ea(s),gb(d));return;
      case 0x2F: if(m==2){if(cc(d))r[s]|=1;return;} ww(m==0?r[s]:ea(s),r[d]);return;
      case 0x30:case 0x31:case 0x32:case 0x33:case 0x34:case 0x35:case 0x37:
        if(m==2){ switch(o){
          case 0x30:if(d==0){dab(s);return;}break;
          case 0x31:if(d==0){r[s]=(s16)(s8)r[s];return;}if(d==10){r[s]=(s16)r[s|1]<0?0xffff:0;return;}if(d==7){u32 v=(s32)gl(s|2)<0?~0u:0;sl(s,v);return;}break;
          case 0x32:{ if(!(d&1)){u8 v=gb(s);sb(s,rot<8>(v,d&4,d&2,d&8));return;} int n; if((d&7)==1)n=(s8)(f16()&0xff);else if((d&7)==3){u16 e=f16();n=(s8)r[e>>8&15];}else break; sb(s,shift<8>(gb(s),n,d&8));return;}
          case 0x33:{ if(!(d&1)){r[s]=rot<16>(r[s],d&4,d&2,d&8);return;} int n; int k=d&7; if(k==1||k==5)n=(s16)f16();else{u16 e=f16();n=(s8)r[e>>8&15];} if(k==1||k==3)r[s]=shift<16>(r[s],n,d&8);else sl(s,shift<32>(gl(s),n,d&8));return;}
          case 0x34:sb(d,addb(gb(d),gb(s),fcw>>7&1));return;
          case 0x35:r[d]=addw(r[d],r[s],fcw>>7&1);return;
          case 0x37:r[d]=subw(r[d],r[s],fcw>>7&1);return; } bad("op",op);}
        { u16 a; if(m==0){u16 e=f16(); a=s?r[s]+e:pc+e;}else{u16 e=f16();a=r[s]+r[e>>8&15];}
          switch(o){case 0x30:sb(d,rb(a));return;case 0x31:r[d]=rw(a);return;case 0x32:wb(a,gb(d));return;case 0x33:ww(a,r[d]);return;case 0x34:r[d]=a;return;case 0x35:sl(d,rl(a));return;case 0x37:wl(a,gl(d));return;} }
        bad("op",op);
      case 0x36: if(m==1){r[d]=ea(s);return;} if(m==2){sb(d,subb(gb(d),gb(s),fcw>>7&1));return;} bad("op",op);
      case 0x3A:case 0x3B: if(m==2){bool w=o&1; u16 e=f16();int c=e>>8&15,D=e>>4&15,x=e&15;int st=(d&8?-1:1)*(w?2:1);
          if((d&7)==1){ if(w)ww(r[D],rw(r[s]));else wb(r[D],rb(r[s])); r[s]+=st;r[D]+=st; if(--r[c]){fcw&=~V_;if(!x)pc-=4;}else fcw|=V_;return;}
          bad("block op",op);}
        if(op==0x7B00){pop(15);u16 f=pop(15);pc=pop(15);fcw=f;return;} bad("op",op);
      case 0x3C: if(m==1){u16 v=0;if(!(op&1))v|=0x800;if(!(op&2))v|=0x1000; if(op&4)fcw|=v;else fcw&=~v;return;} if(m==2){u8 a=gb(s),b=gb(d);sb(s,a>>4|(b<<4));sb(d,(b&0xf0)|(a&15));u8 t=gb(d);fcw&=~Z_;if(!t)fcw|=Z_;return;} bad("op",op);
      case 0x3D: if(m==2){r[s]=d;return;} if(m==1){ if(d==0xA){fcw=r[s]&0xd8fc;return;} if(d==0xD){psap=r[s]&0xff00;return;} if(d==2){r[s]=fcw;return;} if(d==0xB||d==0xC||d==0xF||d==0xE)return; bad("ldctl",op);} bad("op",op);
      case 0x3E: if(m==2){u8 b=gb(d),a=gb(s);sb(s,(a<<4)|(b&15));b=(b&0xf0)|(a>>4);sb(d,b);fcw&=~Z_;if(!b)fcw|=Z_;return;} bad("op",op);
      } bad("op",op);
    }
    switch(hi>>4){
    case 0xC:sb(hi&15,op);return;
    case 0xD:{push(15,pc);s16 x=(s16)(op<<4)>>4;pc-=2*x;return;}
    case 0xE:if(cc(hi&15))pc+=2*(s8)op;return;
    case 0xF:{int n=hi&15; if(op&0x80){if(--r[n])pc-=2*(op&127);}else{u8 v=gb(n)-1;sb(n,v);if(v)pc-=2*(op&127);}return;}
    }
  }
};
