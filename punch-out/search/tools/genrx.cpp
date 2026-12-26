// Turns the fight program of the ROM into C++ (OUT, for src/fastrx.hpp): blocks of instructions with the registers in local variables, one version for each bank.
// The output holds ROM-derived code: keep it in build/, never commit it.
// usage: genrx start.bin OUT FRAMES SEED     random play shows which addresses are run (targets of jumps through tables); what is missing runs on the plain core
#include "../src/key.hpp"
#include "../src/boot.hpp"
#include <cstdarg>
#include <string>
#include <set>
#include <map>
typedef std::string S; enum M{ NO,IMP,IMM,ZP,ZPX,ZPY,AB,ABX,ABY,INX,INY,REL };
static S f(const char*x,...){ char b[900]; va_list v; va_start(v,x); vsnprintf(b,sizeof b,x,v); va_end(v); return b; }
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
// a place in the program: below 0x20000 bank*0x2000 + (pc-0x8000), above 0x20000 + (pc-0xA000)
static int pcof(int k){ return k<0x20000?0x8000|(k&0x1FFF):0xA000+k-0x20000; } static int ofs(int k){ return k<0x20000?k:k-0x6000; } static u8 at(int k){ return PRG[ofs(k)&0x1FFFF]; } static int op16(int k){ return at(k+1)|at(k+2)<<8; }
static int keyof(int from,int t){ return t>=0xA000?0x20000+t-0xA000:t>=0x8000&&from<0x20000?(from&~0x1FFF)|(t&0x1FFF):-1; }
struct I{ int k; Op o; S code; bool end; std::vector<int> next; }; static std::set<int> want,outs; static std::map<int,I> A;
static S jump(int from,int t){ int q=keyof(from,t); if(q<0) return f("pc=0x%X; goto disp;",t); if(A.count(q)) return f("goto B_%05X;",q); outs.insert(q); return f("goto O_%05X;",q); }
static S Tz(int z){ return z>=0xD0&&z<0xDA?S("tc|=1; "):S(); }
static bool make(int k,I&r,int rest){ Op o=::T[at(k)]; r.k=k; r.o=o; r.end=false; r.next.clear(); r.code=""; int pc=pcof(k); if(!o.k||Rx::hook[pc]||(k<0x20000?((k&0x1FFF)+len(o.m)>0x1FFF):pc+len(o.m)>0xFFFA)) return false; int z=at(k+1),n=pc+len(o.m); outs.insert(k); S X=f("{ left+=%d; goto O_%05X; }",rest,k),c,ea; int st=-1; bool dyn=false,rmw=o.k=='m',store=o.k=='w',always=rmw||store;
  switch(o.m){ case ZP: st=z; if(!store) c+=Tz(z); break; case ZPX: case ZPY: c+=Tz(z)+f("{ u16 e_=(u8)(%d + %s);",z,o.m==ZPX?"x":"y"); if(!store) c+=" TC(e_);"; dyn=true; break; case AB: st=op16(k); if(!store) c+=Tz(st); break;
    case ABX: case ABY: { int b=op16(k); const char*i=o.m==ABX?"x":"y"; dyn=true; c+=f("{ u16 e_=0x%X + %s, w_=(u8)(0x%X + %s)|0x%X;",b,i,b&255,i,b&0xFF00); if(!((b+255<0x2000)||(b>=0x8000&&b+255<0x10000))) c+=f(" if(IO(e_)||IO(w_)) %s",X.c_str()); if(b<0x100||b>=0xFF00){ if(always) c+=" TC(w_);"; else c+=" if(w_!=e_) TC(w_);"; if(!store) c+=" TC(e_);"; } break; }
    case INX: dyn=true; c+=Tz(z)+f("{ u8 z_=%d + x; TC(z_); TC((u8)(z_+1)); u16 e_=R[z_]|R[(u8)(z_+1)]<<8;",z); c+=f(" if(IO(e_)) %s",X.c_str()); if(!store) c+=" TC(e_);"; break;
    case INY: dyn=true; c+=Tz(z)+Tz((z+1)&255)+f("{ u16 b_=R[%d]|R[%d]<<8, e_=b_+y, w_=(u8)(b_+y)|(b_&0xFF00); if(IO(e_)||IO(w_)) %s",z,(z+1)&255,X.c_str()); c+=always?" TC(w_);":" if(w_!=e_) TC(w_);"; if(!store) c+=" TC(e_);"; break; default: break; }
  auto ram=[&](){ return st>=0?f("R[0x%X]",st&0x7FF):S("R[e_&0x7FF]"); };
  if(o.k=='r'){ S v; if(o.m==IMM) v=f("%d",z); else if(st>=0){ if(st<0x2000) v=ram(); else if(st>=0x8000){ int q=keyof(k,st); v=q<0?f("pb[0x%X]",st-0x8000):f("%d",at(q)); } else return false; }
      else if(o.m==ZPX||o.m==ZPY) v="R[e_]"; else if((o.m==ABX||o.m==ABY)&&op16(k)+255<0x2000) v="R[e_&0x7FF]"; else v="(e_<0x2000?R[e_&0x7FF]:e_>=0xA000?PRG[0x10000+e_]:pb[e_-0x8000])"; c+=f(" %s(%s);",o.n,v.c_str()); if(dyn) c+=" }"; r.next={n}; }
  else if(o.k=='w'){ if(st>=0x2000){ if((st>>12)==0xA) return false; } else if(dyn){ if(o.m==ZPX||o.m==ZPY) c+=f(" R[e_]=%s;",o.n); else c+=f(" if((e_>>12)==0xA) %s if(e_<0x2000) R[e_&0x7FF]=%s;",X.c_str(),o.n); } else c+=f(" %s=%s;",ram().c_str(),o.n); if(dyn) c+=" }"; r.next={n}; }
  else if(o.k=='m'){ if(st>=0x2000) return false; if(dyn&&o.m!=ZPX) c+=f(" if(e_>=0x2000) %s",X.c_str()); c+=f(" { u8&m_=%s; u8 v_=m_; %s(v_); m_=v_; }",ram().c_str(),o.n); if(dyn) c+=" }"; r.next={n}; }
  else if(o.k=='a'){ c=f("%s(a);",o.n); r.next={n}; } else if(o.k=='i'){ c=o.n; r.next={n}; }
  else if(o.k=='b'){ int t=(n+(i8)z)&0xFFFF; r.next={t,n}; r.end=true; c=f("if(%s) { %s } %s",o.n,jump(k,t).c_str(),jump(k,n).c_str()); }
  else { switch(o.k){
    case 'J': r.end=true; if(op16(k)<0x8000) return false; r.next={op16(k)}; c=jump(k,op16(k)); break;
    case 'j': { r.end=true; int q=op16(k),q2=(q&0xFF00)|((q+1)&255); if(q>=0x2000&&q<0xA000) return false; S l=q<0x2000?f("R[0x%X]",q&0x7FF):f("%d",PRG[0x10000+q]),h=q<0x2000?f("R[0x%X]",q2&0x7FF):f("%d",PRG[0x10000+q2]); if(q<0x2000){ l=f("R[0x%X]",q&0x7FF); c=Tz(q)+Tz(q2); } c+=f("{ u16 t_=%s|%s<<8; if(t_<0x8000) %s pc=t_; goto disp; }",l.c_str(),h.c_str(),X.c_str()); break; }
    case 'C': r.end=true; if(op16(k)<0x8000) return false; r.next={op16(k),n}; c=f("R[0x100|s]=%d; s--; R[0x100|s]=%d; s--; ",(pc+2)>>8,(pc+2)&255)+jump(k,op16(k)); break;
    case 'R': r.end=true; c=f("{ u16 t_=(R[0x100|(u8)(s+1)]|R[0x100|(u8)(s+2)]<<8)+1; if(t_<0x8000) %s s+=2; pc=t_; goto disp; }",X.c_str()); break;
    case 'h': r.next={n}; c="R[0x100|s]=a; s--;"; break; case 'H': r.next={n}; c="R[0x100|s]=GETP()|48; s--;"; break;
    case 'l': r.next={n}; c="s++; a=R[0x100|s]; NZ(a);"; break; case 'L': r.next={n}; c="{ s++; u8 q_=(R[0x100|s]&~16)|32; SETP(q_); }"; break; default: return false; } }
  r.code=f("CV(0x%X); ",k<0x20000?k:0x10000+pc)+c; return true; }
int main(int c,char**v){ if(c<5||!load_rom(ROMFILE)) return 1; Rx::init(); ops(); std::vector<int> todo; auto add=[&](int q){ if(q>=0&&want.insert(q).second) todo.push_back(q); }; add(keyof(0x20000,PRG[0x1FFFA]|PRG[0x1FFFB]<<8));
  { static std::set<int> seen; SEEN=&seen; for(int k=0;k<14;k++){ static Nes n; bootfight(n,k); static Rx m; m.from(n); static u8 s0[2048]; memcpy(s0,m.ram,2048); u8 sp=m.s; unsigned r=atoi(v[4]); auto rnd=[&]{ r=r*1664525u+1013904223u; return r>>16; }; long N=atol(v[3]); for(long i=0;i<N;i++){ u8 l[24]; for(auto&x:l) x=(rnd()&1)?rnd()&1:rnd()&7; int ii=rnd()%4?0:rnd()%NINT; bool ok=m.frame(INT[ii],l,24); if(!ok||m.ram[0]!=1||rnd()%6000==0){ m.load(s0); m.s=sp; } } } for(int q:seen) add(q); printf("%zu places seen in random play; ",seen.size()); }
  while(!todo.empty()){ int q=todo.back(); todo.pop_back(); I r; if(make(q,r,0)){ A[q]=r; for(int t:r.next) add(keyof(q,t)); } else { int L=len(::T[at(q)].m); if(Rx::hook[pcof(q)]==0&&::T[at(q)].k&&!strchr("JjRIC",::T[at(q)].k)) add(keyof(q,pcof(q)+L)); if(::T[at(q)].k=='C') add(keyof(q,pcof(q)+3)); } }
  outs.clear(); std::set<int> lead; { std::set<int> pred; for(auto&a:A) for(int t:a.second.next){ int q=keyof(a.first,t); if(a.second.end) lead.insert(q); else pred.insert(q); } for(auto&a:A) if(!pred.count(a.first)) lead.insert(a.first); }
  FILE*o=fopen(v[2],"w"); fprintf(o,"// made by tools/genrx.cpp from the ROM: never commit\n"); std::set<int> done; S body; long blocks=0;
  for(auto&a:A){ int q=a.first; if(done.count(q)) continue; std::vector<int> b; int t=q; while(A.count(t)&&!done.count(t)&&(b.empty()||!lead.count(t))&&b.size()<16){ b.push_back(t); done.insert(t); if(A[t].end) break; t=keyof(t,A[t].next[0]); } int L=b.size();
    outs.insert(q); body+=f("B_%05X: if(left<%d) goto O_%05X; left-=%d;\n",q,L,q,L); for(int i=0;i<L;i++){ I r; make(b[i],r,L-i); if(i) body+=f(" I_%05X: ",b[i]); body+="  "+r.code+"\n"; } if(!A[b.back()].end) body+="  "+jump(b.back(),A[b.back()].next[0])+"\n";
    for(int i=1;i<L;i++){ outs.insert(b[i]); body+=f("B_%05X: if(left<%d) goto O_%05X; left-=%d; goto I_%05X;\n",b[i],L-i,b[i],L-i,b[i]); } blocks++; }
  fprintf(o,"static void*const TB[0x26000]={"); for(int i=0;i<0x26000;i++) if(A.count(i)) fprintf(o,"&&B_%05X,",i); else fputs("0,",o); fprintf(o,"};\n goto disp;\n%s",body.c_str()); for(int q:outs) fprintf(o,"O_%05X: pc=0x%X; goto out;\n",q,pcof(q)); fclose(o); printf("%zu instructions in %ld blocks\n",A.size(),blocks); }
