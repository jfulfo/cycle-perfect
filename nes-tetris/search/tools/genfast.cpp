// Turns the program in the ROM into C++ (OUT, for src/fast.hpp): whole blocks of instructions with the registers in local variables.
// The output holds ROM-derived code: keep it in build/, never commit it.
// usage: genfast ROM OUT [MOVIE PICTURES]     the movie only shows which addresses are run (targets of jumps through tables)
#include "nes.hpp"
#include <cstdarg>
#include <vector>
#include <string>
#include <set>
#include <map>
#include <algorithm>
typedef std::string S; enum M{ NO,IMP,IMM,ZP,ZPX,ZPY,AB,ABX,ABY,INX,INY,REL };
static S f(const char*x,...){ char b[700]; va_list v; va_start(v,x); vsnprintf(b,sizeof b,x,v); va_end(v); return b; }
struct Op{ char k; const char*n; M m; }; static Op T[256]; // k: r read, w store, m read-modify-write, a the same on A, i implied, b branch, or one of the specials J j C R I h H l L
static void ops(){ for(auto&t:T) t={0,"",NO}; auto grp=[&](const char*n,int b){ T[b|9]={'r',n,IMM};T[b|5]={'r',n,ZP};T[b|0x15]={'r',n,ZPX};T[b|0xD]={'r',n,AB};T[b|0x1D]={'r',n,ABX};T[b|0x19]={'r',n,ABY};T[b|1]={'r',n,INX};T[b|0x11]={'r',n,INY}; };
  grp("ORA",0);grp("AND",0x20);grp("EOR",0x40);grp("ADC",0x60);grp("LDA",0xA0);grp("CMP",0xC0);grp("SBC",0xE0);
  T[0x85]={'w',"a",ZP};T[0x95]={'w',"a",ZPX};T[0x8D]={'w',"a",AB};T[0x9D]={'w',"a",ABX};T[0x99]={'w',"a",ABY};T[0x81]={'w',"a",INX};T[0x91]={'w',"a",INY};
  T[0x86]={'w',"x",ZP};T[0x96]={'w',"x",ZPY};T[0x8E]={'w',"x",AB};T[0x84]={'w',"y",ZP};T[0x94]={'w',"y",ZPX};T[0x8C]={'w',"y",AB};
  T[0xA2]={'r',"LDX",IMM};T[0xA6]={'r',"LDX",ZP};T[0xB6]={'r',"LDX",ZPY};T[0xAE]={'r',"LDX",AB};T[0xBE]={'r',"LDX",ABY};
  T[0xA0]={'r',"LDY",IMM};T[0xA4]={'r',"LDY",ZP};T[0xB4]={'r',"LDY",ZPX};T[0xAC]={'r',"LDY",AB};T[0xBC]={'r',"LDY",ABX};
  T[0xE0]={'r',"CPX",IMM};T[0xE4]={'r',"CPX",ZP};T[0xEC]={'r',"CPX",AB};T[0xC0]={'r',"CPY",IMM};T[0xC4]={'r',"CPY",ZP};T[0xCC]={'r',"CPY",AB};T[0x24]={'r',"BIT",ZP};T[0x2C]={'r',"BIT",AB};
  const char*sh[4]={"ASL","ROL","LSR","ROR"}; for(int i=0;i<4;i++){ int b=i*0x20; T[b|0xA]={'a',sh[i],IMP};T[b|6]={'m',sh[i],ZP};T[b|0x16]={'m',sh[i],ZPX};T[b|0xE]={'m',sh[i],AB};T[b|0x1E]={'m',sh[i],ABX}; }
  T[0xE6]={'m',"INC",ZP};T[0xF6]={'m',"INC",ZPX};T[0xEE]={'m',"INC",AB};T[0xFE]={'m',"INC",ABX};T[0xC6]={'m',"DEC",ZP};T[0xD6]={'m',"DEC",ZPX};T[0xCE]={'m',"DEC",AB};T[0xDE]={'m',"DEC",ABX};
  T[0xAA]={'i',"x=a;NZ(x);",IMP};T[0xA8]={'i',"y=a;NZ(y);",IMP};T[0x8A]={'i',"a=x;NZ(a);",IMP};T[0x98]={'i',"a=y;NZ(a);",IMP};T[0xBA]={'i',"x=s;NZ(x);",IMP};T[0x9A]={'i',"s=x;",IMP};
  T[0xE8]={'i',"x++;NZ(x);",IMP};T[0xC8]={'i',"y++;NZ(y);",IMP};T[0xCA]={'i',"x--;NZ(x);",IMP};T[0x88]={'i',"y--;NZ(y);",IMP};
  T[0x18]={'i',"C=0;",IMP};T[0x38]={'i',"C=1;",IMP};T[0x58]={'i',"P0&=~4;",IMP};T[0x78]={'i',"P0|=4;",IMP};T[0xB8]={'i',"V=0;",IMP};T[0xD8]={'i',"P0&=~8;",IMP};T[0xF8]={'i',"P0|=8;",IMP};T[0xEA]={'i',"",IMP};
  T[0x10]={'b',"!(N&128)",REL};T[0x30]={'b',"N&128",REL};T[0x50]={'b',"!V",REL};T[0x70]={'b',"V",REL};T[0x90]={'b',"!C",REL};T[0xB0]={'b',"C",REL};T[0xD0]={'b',"Z",REL};T[0xF0]={'b',"!Z",REL};
  T[0x4C]={'J',"",AB};T[0x6C]={'j',"",AB};T[0x20]={'C',"",AB};T[0x60]={'R',"",IMP};T[0x40]={'I',"",IMP};T[0x48]={'h',"",IMP};T[0x08]={'H',"",IMP};T[0x68]={'l',"",IMP};T[0x28]={'L',"",IMP}; }
static int len(M m){ return m==IMP?1:(m==AB||m==ABX||m==ABY)?3:2; }
static u8 at(int q){ return PRG[q&0x7FFF]; } static int op16(int q){ return at(q+1)|at(q+2)<<8; }
static bool io(int e){ return e>=0x2000&&e<0x8000; }
struct I{ int pc; Op o; int max; S code; bool end; std::vector<int> next; };
static std::set<int> want; static std::map<int,I> A; static bool wait(int q){ return Nes::inwait(q); }
static S go(int q){ return A.count(q)?f("goto B_%04X;",q):f("goto O_%04X;",q); } static std::set<int> outs; static S leave(int q){ outs.insert(q); return f("goto O_%04X;",q); }
static S jump(int q){ if(!A.count(q)) return leave(q); return go(q); }
// one instruction; false: leave it to the interpreter
static bool make(int pc,I&r,bool emit){ Op o=T[at(pc)]; r.pc=pc; r.o=o; r.end=false; r.next.clear(); r.code=""; if(!o.k||wait(pc)||pc+len(o.m)>0xFFFA) return false; int z=at(pc+1),n=pc+len(o.m); S c,X=emit?leave(pc):S("goto O_;"),ea; int cy=2; bool dyn=false; int st=-1; // st: address known now
  switch(o.m){ case ZP: st=z; cy=3; break; case ZPX: case ZPY: ea=f("(u8)(%d+%s)",z,o.m==ZPX?"x":"y"); cy=4; break; case AB: st=op16(pc); cy=4; break;
    case ABX: case ABY: { int b=op16(pc); const char*i=o.m==ABX?"x":"y"; cy=4; dyn=true; bool safe=(b+255<0x2000)||(b>=0x8000&&b+255<0x10000); c+=f("{ u16 e_=0x%X + %s, w_=(u8)(0x%X + %s)|0x%X;",b,i,b&255,i,b&0xFF00); if(!safe) c+=f(" if(IO(e_)||IO(w_)) %s",X.c_str()); ea="e_"; break; }
    case INX: c+=f("{ u8 z_=%d+x; u16 e_=R[z_]|R[(u8)(z_+1)]<<8, w_=e_; if(IO(e_)) %s",z,X.c_str()); ea="e_"; cy=6; dyn=true; break;
    case INY: c+=f("{ u16 b_=R[%d]|R[%d]<<8, e_=b_+y, w_=(u8)(b_+y)|(b_&0xFF00); if(IO(e_)||IO(w_)) %s",z,(z+1)&255,X.c_str()); ea="e_"; cy=5; dyn=true; break; default: break; }
  auto ram=[&](){ return st>=0?f("R[0x%X]",st&0x7FF):dyn?S("R[e_&0x7FF]"):"R["+ea+"]"; };
  if(o.k=='r'){ S v; if(o.m==IMM) v=f("%d",z); else if(st>=0){ if(st<0x2000) v=ram(); else if(st>=0x8000) v=f("%d",at(st)); else if(st==0x4016) v="PAD1()"; else if(st==0x4017) v="PAD2()"; else return false; } else if(!dyn) v=ram(); else v="(e_<0x2000?R[e_&0x7FF]:PRG[e_&0x7FFF])";
    c+=f(" %s(%s);",o.n,v.c_str()); bool cr=o.m==ABX||o.m==ABY||o.m==INY; if(cr) c+=" left-=w_!=e_;"; c+=f(" left-=%d; e=0;",cy); if(dyn) c+=" }"; r.max=cy+cr; r.next={n}; }
  else if(o.k=='w'){ if(o.m==ABX||o.m==ABY) cy=5; if(o.m==INY) cy=6; if(st>=0x2000){ if((st>=0x4000&&st<0x4018&&st!=0x4014&&st!=0x4015&&st!=0x4017)||(st<0x4000&&((st&7)==1||(st&7)>=5))) c+=f(" n.cyc=ev-left+%d; n.iowr(0x%X,%s);",cy,st,o.n); else return false; }
    else { if(dyn) c+=f(" if(e_>=0x2000) %s",X.c_str()); c+=f(" %s=%s;",ram().c_str(),o.n); } c+=f(" left-=%d; e=0;",cy); if(dyn) c+=" }"; r.max=cy; r.next={n}; }
  else if(o.k=='m'){ if(st>=0x2000) return false; cy=o.m==ZP?5:o.m==ABX?7:6; if(dyn) c+=f(" if(e_>=0x2000) %s",X.c_str()); c+=f(" { u8&m_=%s; u8 v_=m_; %s(v_); m_=v_; } left-=%d; e=0;",ram().c_str(),o.n,cy); if(dyn) c+=" }"; r.max=cy; r.next={n}; }
  else if(o.k=='a'){ c=f("%s(a); left-=2; e=0;",o.n); r.max=2; r.next={n}; }
  else if(o.k=='i'){ c=f("%s left-=2; e=0;",o.n); r.max=2; r.next={n}; }
  else if(o.k=='b'){ int t=(n+(i8)z)&0xFFFF; bool cr=(t^n)&0xFF00; r.max=cr?4:3; r.next={t,n}; r.end=true; if(emit) c=f("if(%s){ left-=%d; e=%d; %s } left-=2; e=0; %s",o.n,r.max,!cr,jump(t).c_str(),jump(n).c_str()); }
  else { r.end=true; switch(o.k){
    case 'J': r.max=3; r.next={op16(pc)}; if(op16(pc)<0x8000) return false; if(emit) c="left-=3; e=0; "+jump(op16(pc)); break;
    case 'j': { int q=op16(pc),q2=(q&0xFF00)|((q+1)&255); r.max=5; if(io(q)) return false; S l=q<0x2000?f("R[0x%X]",q&0x7FF):f("%d",at(q)),h=q<0x2000?f("R[0x%X]",q2&0x7FF):f("%d",at(q2)); c=f("{ u16 t_=%s|%s<<8; if(t_<0x8000) %s left-=5; e=0; pc=t_; goto disp; }",l.c_str(),h.c_str(),X.c_str()); break; }
    case 'C': { int t=op16(pc); if(t<0x8000) return false; r.max=6; r.next={t,n}; c=f("R[0x100|s]=%d; s--; R[0x100|s]=%d; s--; left-=6; e=0; ",(pc+2)>>8,(pc+2)&255); if(emit) c+=jump(t); break; }
    case 'R': r.max=6; c=f("{ u16 t_=(R[0x100|(u8)(s+1)]|R[0x100|(u8)(s+2)]<<8)+1; if(t_<0x8000) %s s+=2; left-=6; e=0; pc=t_; goto disp; }",X.c_str()); break;
    case 'I': r.max=6; c=f("{ u16 t_=R[0x100|(u8)(s+2)]|R[0x100|(u8)(s+3)]<<8; if(t_<0x8000) %s u8 q_=(R[0x100|(u8)(s+1)]&~16)|32; SETP(q_); s+=3; left-=6; e=0; pc=t_; goto disp; }",X.c_str()); break;
    case 'h': r.max=3; r.end=false; r.next={n}; c="R[0x100|s]=a; s--; left-=3; e=0;"; break; case 'H': r.max=3; r.end=false; r.next={n}; c="R[0x100|s]=GETP()|48; s--; left-=3; e=0;"; break;
    case 'l': r.max=4; r.end=false; r.next={n}; c="s++; a=R[0x100|s]; NZ(a); left-=4; e=0;"; break; case 'L': r.max=4; r.end=false; r.next={n}; c="{ s++; u8 q_=(R[0x100|s]&~16)|32; SETP(q_); left-=4; e=0; }"; break; default: return false; } }
  // the loop "store A through a pointer, count Y down": all at once if it stays in RAM and does not touch its pointer
  if(o.k=='w'&&o.m==INY&&at(pc+2)==0x88&&at(pc+3)==0xD0&&at(pc+4)==0xFB&&((pc^(pc+5))&0xFF00)==0){ c=f("{ u16 b_=R[%d]|R[%d]<<8; int k_=y?y:256; if(b_>=0x100&&b_+255<0x800&&left>=11*k_){ if(!y) R[b_]=a; memset(R+b_+1,a,y?y:255); y=0; NZ(y); left-=11*k_-1; e=0; %s } }\n  ",z,(z+1)&255,emit?jump(pc+5).c_str():"")+c; }
  r.code=c; return true; }
int main(int c,char**v){ if(c<3||!load_rom(v[1])) return 1; ops(); std::vector<int> todo; auto add=[&](int q){ if(q>=0x8000&&want.insert(q).second) todo.push_back(q); }; add(PRG[0x7FFC]|PRG[0x7FFD]<<8); add(PRG[0x7FFA]|PRG[0x7FFB]<<8);
  if(c>4){ FILE*g=fopen(v[3],"rb"); long N=atol(v[4]); static Nes n; n.power(0,0); for(long k=0;k<N;k++){ int b=fgetc(g); if(b==EOF) break; n.pad=b; n.boundary=0; while(!n.boundary){ add(n.pc); n.one(); n.skipidle(); } } fclose(g); }
  while(!todo.empty()){ int q=todo.back(); todo.pop_back(); I r; if(make(q,r,false)){ A[q]=r; for(int t:r.next) add(t); if(r.o.k=='w'&&r.o.m==INY) {} } else { int L=len(T[at(q)].m); if(T[at(q)].k&&!strchr("JjRI",T[at(q)].k)) add(q+L); } }
  std::set<int> lead; for(auto&a:A){ if(a.second.end) for(int t:a.second.next) lead.insert(t); if(a.second.o.k=='w'&&a.second.o.m==INY) lead.insert(a.first); }
  { std::set<int> pred; for(auto&a:A) if(!a.second.end) for(int t:a.second.next) pred.insert(t); for(auto&a:A) if(!pred.count(a.first)) lead.insert(a.first); } lead.insert(PRG[0x7FFA]|PRG[0x7FFB]<<8);
  FILE*o=fopen(v[2],"w"); unsigned long long h=1469598103934665603ull; for(u8 b:PRG) h=(h^b)*1099511628211ull; fprintf(o,"// made by tools/genfast.cpp from the ROM: never commit\n#ifdef FAST_HASH\nstatic const unsigned long long fast_hash=0x%llXull;\n#else\n",h);
  std::map<int,int> rest; long blocks=0; std::set<int> done; S body; 
  for(auto&a:A){ int q=a.first; if(done.count(q)) continue; std::vector<int> b; int t=q; while(A.count(t)&&!done.count(t)&&(b.empty()||!lead.count(t))&&b.size()<10){ b.push_back(t); done.insert(t); if(A[t].end) break; t=A[t].next[0]; }
    int m=0; for(int i=(int)b.size()-1;i>=0;i--){ m+=A[b[i]].max; rest[b[i]]=m; } body+=f("B_%04X: if(left<%d) %s\n",b[0],rest[b[0]],leave(b[0]).c_str()); for(size_t i=0;i<b.size();i++){ I r; make(b[i],r,true); if(i) body+=f(" I_%04X: ",b[i]); body+="  "+r.code+"\n"; } if(!A[b.back()].end) body+="  "+jump(A[b.back()].next[0])+"\n"; for(size_t i=1;i<b.size();i++) body+=f("B_%04X: if(left<%d) %s goto I_%04X;\n",b[i],rest[b[i]],leave(b[i]).c_str(),b[i]); blocks++; }
  for(auto&a:A) body+=""; fprintf(o,"static void*const TB[0x8000]={"); for(int i=0x8000;i<0x10000;i++) if(A.count(i)) fprintf(o,"&&B_%04X,",i); else fputs("0,",o); fprintf(o,"};\n goto disp;\n%s",body.c_str()); for(int q:outs) fprintf(o,"O_%04X: pc=0x%X; goto out;\n",q,q); fprintf(o,"#endif\n"); fclose(o); printf("%zu instructions in %ld blocks\n",A.size(),blocks); }
