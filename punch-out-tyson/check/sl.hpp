#pragma once
// second, slimmer machine for trying every button setting and every random choice: 2 KB memory + registers, splits itself at the place where a free value is really read
#define main look_main
#include "look.cpp"
#undef main
struct Sm{ u8 r[2048]; u16 pc; u8 a,x,y,s,p,bank; u8 c18,fH,fL; u16 sy; u16 dm; u32 set[81]; u8 st; }; // sy: bit k = cell D0+k still free
static int NSET=0; static std::vector<std::array<u8,12>> SET; static std::vector<u32> MASK[12][256]; static int NW=0;
static void mksets(int which,int leaveout=-1){ // 0: all 2592 ; 1: the 21 settings
 SET.clear(); static const u8 bit[4]={0x80,0x40,0x10,0x20}; if(which==0) for(int dir=0;dir<16;dir++)for(int m=0;m<2;m++)for(int q=0;q<81;q++){ std::array<u8,12> s{}; s[0]=s[2]=dir; s[3]=m?1:dir?0x81:0; int y=q; for(int k=0;k<4;k++){ int r=y%3; y/=3; if(r){ s[0]|=bit[k]; s[4+2*k]=bit[k]; s[5+2*k]=r==1?0x81:1; } } SET.push_back(s); }
 else { static const u8 T[21][10]={{0},{0x80,0,0,0x80,0x81},{0x88,8,1,0x80,0x81},{0x40,0,0,0,0,0x40,0x81},{0x48,8,1,0,0,0x40,0x81},{0x10,0,0,0,0,0,0,0x10,0x81},{1,1,0x81},{2,2,0x81},{4,4,0x81},{8,8,0x81},{1,1,1},{2,2,1},{4,4,1},{8,8,1},{9,9,0x81},{0xa,0xa,0x81},{0xc,0xc,0x81},{0x18,8,1,0,0,0,0,0x10,0x81},{9,9,1},{0xa,0xa,1},{0xc,0xc,1}}; for(int i=0;i<21;i++){ if(i==leaveout)continue; std::array<u8,12> s{}; s[0]=T[i][0]; for(int j=1;j<9;j++)s[j+1]=T[i][j]; SET.push_back(s); } }
 NSET=SET.size(); NW=(NSET+31)/32; for(int c=0;c<12;c++)for(int v=0;v<256;v++){ MASK[c][v].assign(NW,0); } for(int i=0;i<NSET;i++)for(int c=0;c<12;c++)MASK[c][SET[i][c]][i/32]|=1u<<(i%32); }
struct Mach{ Sm m; std::vector<Sm> todo; const u8*fix; bool err=false; char msg[200]; bool skip=true; const std::vector<std::pair<u32,u8>>*tape=0; bool ftape(){ u32 k=ip<0xa000?(m.bank<<16|ip):ip; while(tp<tape->size()&&(*tape)[tp].first!=k)tp++; if(tp>=tape->size())return false; m.r[0x18]=(*tape)[tp++].second; return true; } size_t tp=0; const u8*tb=0; long steps=0,steps0=0; std::map<int,long>*prof=0; bool relax=true,falls=false; u32 skipset=0xffffffff;
 const u8*bp; void setb(){ bp=&rom.prg[(m.bank&(rom.nb-1))*8192]; } Mach(){ fix=&rom.prg[(rom.nb-3)*8192]; bp=fix; }
 inline u8 prg(u16 A){ return A<0xA000? bp[A&0x1fff]: fix[A-0xA000]; }
 u16 ip; u8 sa,sx,sy_,ss,sp; u8 tog=0;
 void fork(const Sm&q){ todo.push_back(q); }
 Sm back(){ Sm q=m; q.pc=ip; q.a=sa;q.x=sx;q.y=sy_;q.s=ss;q.p=sp; return q; } // the machine before the present instruction (nothing written yet)
 std::map<u32,std::vector<u8>> cache;
 void opts18(std::vector<u8>&o){ // which values of the random number lead to different decisions here
  o.clear(); int site=ip<0xa000?(m.bank<<16|ip):ip; if(site==0xB1E1||site==0xB342){ for(int i=0;i<8;i++)o.push_back(i); return; } if(site==0xB210){ o={0,2}; return; } if(site==0xB37A){ for(int i=0;i<8;i++)o.push_back(i<<5); return; }
  if(site==0xAEB7||site==0x785EE*0+(0xB<<16|0x85EE)||site==(7<<16|0x9117)){ u8 EF=m.r[0xef],EE=m.r[0xee]; bool y=false,n=false; u8 vy=0,vn=0; for(int v=0;v<256;v++){ u8 e=v&EE; bool ca; if(site==(0xB<<16|0x85EE)){ // rotated three times, the carry is thrown away by CLC; 0 becomes at least 1
      u8 e2=(u8)(e+1); if(!e2)e2=1; ca=EF>=e2; } else { ca= e==EF? false: EF>=e; } if(ca){ if(!y){y=true;vy=v;} } else if(!n){n=true;vn=v;} } if(site==(0xB<<16|0x85EE)&&m.r[0x50]==1&&0){ o.push_back(vn); return; } if(y)o.push_back(vy); if(n)o.push_back(vn); return; }
  err=true; snprintf(msg,200,"random number read at unknown place %X",site); o.push_back(0); }
 u8 rd(u16 A){ if(A<0x2000){ A&=0x7ff; if(A<0x100){ if(A==0x18){ u8 op=prg(ip); if(op==0xA5){ if(tape){ if(!ftape()) {err=true;snprintf(msg,200,"tape end at %04X",ip);} } else if(m.c18)m.c18=0; else { static thread_local std::vector<u8> o; opts18(o); for(size_t i=1;i<o.size();i++){ Sm q=back(); q.r[0x18]=o[i]; q.c18=1; fork(q);} m.r[0x18]=o[0]; } } else if(op==0x66&&tape){ ftape(); } }
     else if(A>=0xd0&&A<0xdc&&(m.sy>>(A-0xd0)&1)){ int c=A-0xd0; if(tb){ m.r[A]=tb[c]; m.sy&=~(1<<c);} else { bool first=true; Sm q0=back(); u8 v0=0; u32 keep[81]; for(int v=0;v<256;v++){ auto&k=MASK[c][v]; bool any=false; for(int w=0;w<NW;w++)if(m.set[w]&k[w]){any=true;break;} if(!any)continue; if(first){ first=false; v0=v; for(int w=0;w<NW;w++)keep[w]=m.set[w]&k[w]; } else { Sm q=q0; for(int w=0;w<NW;w++)q.set[w]&=k[w]; q.r[A]=v; q.sy&=~(1<<c); fork(q);} } for(int w=0;w<NW;w++)m.set[w]=keep[w]; m.r[A]=v0; m.sy&=~(1<<c); } } } return m.r[A]; }
  if(A>=0x8000)return prg(A); if(A<0x4000){ if((A&7)==2){ tog^=0x40; return tog|0x80; } return 0; } if(A==0x4016||A==0x4017)return 0x40; if(A>=0x6000&&A<0x8000){ err=true; snprintf(msg,200,"read of cartridge memory %04X at %04X",A,ip); } return 0; }
 void wr(u16 A,u8 V){ if(A<0x2000){ A&=0x7ff; if(A>=0xd0&&A<0xdc)m.sy&=~(1<<(A-0xd0)); m.r[A]=V; return; } if(A>=0xA000&&A<0xB000){m.bank=V&15;setb();} }
 void NZ(u8 r){ m.p=(m.p&0x7d)|(r&0x80)|(r?0:2); }
 u8 F8(){ return prg(m.pc++); }
 void step(); 
 bool picture(){ setb(); // from the waiting loop to the waiting loop
  u8 s0=m.s; m.r[0x100|m.s--]=m.pc>>8; m.r[0x100|m.s--]=m.pc&255; m.r[0x100|m.s--]=(m.p&~0x10)|0x20; m.p|=4; m.pc=prg(0xfffa)|prg(0xfffb)<<8; m.st=s0; return finish(); }
 bool finish(){ setb(); u8 s0=m.st; int k=0; while(true){ if(m.s==s0&&(m.pc==0xAF06||m.pc==0xAF08)&&m.r[0x1f])return true; step(); if(err)return false; if(++k>30000){ err=true; snprintf(msg,200,"no end, pc %04X",m.pc); return false; } } }
};
inline void Mach::step(){ 
 if(skip&&m.pc>=0x8000){ int k=-1; switch(m.pc){ case 0xAF8D:k=0;break; case 0xAFBD:k=1;break; case 0xB034:k=2;break; case 0xC890:k=3;break; case 0xA09A:k=5;break; case 0xA9DF:k=6;break; case 0xAF73:k=7;break; case 0xA774:k=8;break; case 0xAA9F:k=9;break; case 0xAF0B:k=10;break; case 0xC24A:k=11;break; case 0xC041:case 0xC079:case 0xC09D:case 0xC0BB:case 0xC0E0:k=12;break; case 0xBE1A:k=13;break; case 0x8000: if(m.bank==8)k=4; break; case 0x80CA: break; case 0xC440:k=14;break; case 0x800F: if(m.bank==7)k=15; break; case 0x8012: if(m.bank==7)k=16; break; case 0x8006: if(m.bank==7)k=17; break; case 0x800C: if(m.bank==7)k=18; break; }
  if(k>=0&&(skipset>>k&1)){ if(k==9)m.r[0x60]=0; if(k==17){ if(m.r[0x390]==1){ m.r[0x392]=m.r[0x391]; m.r[0x399]=m.r[0x398]; } else k=-1; } if(k>=0){ if(k==11)m.r[0x410]&=0x7f; u16 l=m.r[0x100|(u8)(m.s+1)]|m.r[0x100|(u8)(m.s+2)]<<8; m.s+=2; m.pc=l+1; return; } } }
 if(m.bank==7){ if(m.pc==0x8505&&m.x==9)m.dm+=m.a; if(relax){ if(falls&&m.pc==0x8507&&m.x==9&&!(m.fL&2)){ m.fL|=2; Sm q=m; q.r[0x398]=q.r[0x399]=1; fork(q); } if(m.pc==0x8507&&m.x==2&&!m.fH){ m.fH=1; Sm q=m; q.r[0x391]=q.r[0x392]=1; fork(q); } if(m.pc==0x843E&&m.r[0xbc]&&!(m.fL&1)){ m.fL|=1; Sm q=m; q.r[0x323]=0;q.r[0x324]=1; fork(q); } } }
 if(prof&&m.pc>=0x8000)(*prof)[(m.pc<0xa000?m.bank<<16:0xd0000)|(m.pc&0xffc0)]++; if(falls){ if(m.pc==0xB2A3&&!(m.fL&4)){ m.fL|=4; Sm q=m; q.r[0x3c1]=0x0c; fork(q); } else if(m.pc==0xB2FB&&!(m.fL&8)){ m.fL|=8; Sm q=m; q.r[0x3c9]=8;q.r[0x3ca]=1; fork(q); } else if(m.pc==0xB338&&!(m.fL&16)){ m.fL|=16; Sm q=m; q.r[0x391]=q.r[0x392]=0x30; fork(q); } }
 ip=m.pc; sa=m.a;sx=m.x;sy_=m.y;ss=m.s;sp=m.p; steps++; u8 op=prg(m.pc++); u16 A=0; u8 q8; auto&a=m.a; auto&x=m.x; auto&y=m.y; auto&p=m.p; auto&pc=m.pc;
 auto ABS=[&]{ A=F8(); A|=F8()<<8; };
 auto adc=[&](u8 q){ int r=a+q+(p&1); p=(p&0xbe)|(r>255?1:0)|((~(a^q)&(a^r)&0x80)?0x40:0); a=r; NZ(a); };
 auto cmp=[&](u8 r,u8 q){ p=(p&0xfe)|(r>=q?1:0); NZ(r-q); };
 auto shf=[&](int k,u8 q)->u8{ u8 c=p&1,r; switch(k){case 0:p=(p&0xfe)|(q>>7);r=q<<1;break;case 1:p=(p&0xfe)|(q>>7);r=q<<1|c;break;case 2:p=(p&0xfe)|(q&1);r=q>>1;break;case 3:p=(p&0xfe)|(q&1);r=q>>1|c<<7;break;case 6:r=q-1;break;default:r=q+1;} NZ(r); return r; };
 int cc=op&3,bb=(op>>2)&7,aa=op>>5;
 if(cc==1){ switch(bb){case 0:{u8 z=F8()+x; A=rd(z); A|=rd((u8)(z+1))<<8;break;} case 1:A=F8();break; case 2:A=pc++;break; case 3:ABS();break; case 4:{u8 z=F8(); u16 b=rd(z); b|=rd((u8)(z+1))<<8; A=b+y;break;} case 5:A=(u8)(F8()+x);break; case 6:ABS();A+=y;break; case 7:ABS();A+=x;break;} if(op==0x89){err=true;snprintf(msg,200,"bad code at %04X",ip);return;} if(aa==4){wr(A,a);return;} q8=rd(A); switch(aa){case 0:a|=q8;NZ(a);break;case 1:a&=q8;NZ(a);break;case 2:a^=q8;NZ(a);break;case 3:adc(q8);break;case 5:a=q8;NZ(a);break;case 6:cmp(a,q8);break;case 7:adc(~q8);break;} return; }
 if(cc==2&&(bb&1)){ u8 r=(aa==4||aa==5)?y:x; switch(bb){case 1:A=F8();break;case 3:ABS();break;case 5:A=(u8)(F8()+r);break;case 7:ABS();A+=r;break;} if(aa==4){wr(A,x);return;} if(aa==5){x=rd(A);NZ(x);return;} q8=rd(A); wr(A,shf(aa,q8)); return; }
 if((op&0x1f)==0x10){ int8_t o=F8(); static const u8 fl[4]={0x80,0x40,1,2}; bool set=(p&fl[op>>6])!=0; if(set==((op>>5)&1))pc+=o; return; }
 auto psh=[&](u8 v){ m.r[0x100|m.s--]=v; }; auto pul=[&]()->u8{ return m.r[0x100|++m.s]; };
 switch(op){ case 0x0a:a=shf(0,a);return; case 0x2a:a=shf(1,a);return; case 0x4a:a=shf(2,a);return; case 0x6a:a=shf(3,a);return; case 0x8a:a=x;NZ(a);return; case 0x9a:m.s=x;return; case 0xaa:x=a;NZ(x);return; case 0xba:x=m.s;NZ(x);return; case 0xca:x--;NZ(x);return; case 0xea:return;
 case 0x18:p&=~1;return; case 0x38:p|=1;return; case 0x58:p&=~4;return; case 0x78:p|=4;return; case 0x98:a=y;NZ(a);return; case 0xb8:p&=~0x40;return; case 0xd8:p&=~8;return; case 0xf8:p|=8;return; case 0x88:y--;NZ(y);return; case 0xa8:y=a;NZ(y);return; case 0xc8:y++;NZ(y);return; case 0xe8:x++;NZ(x);return;
 case 0x08:psh(p|0x30);return; case 0x28:p=(pul()&~0x10)|0x20;return; case 0x48:psh(a);return; case 0x68:a=pul();NZ(a);return; case 0x20:{u16 l=F8(); psh(pc>>8);psh(pc&255); pc=l|F8()<<8;return;} case 0x60:{u16 l=pul(); pc=(l|pul()<<8)+1;return;} case 0x40:{p=(pul()&~0x10)|0x20;u16 l=pul();pc=l|pul()<<8;return;}
 case 0x4c:ABS();pc=A;return; case 0x6c:{ABS();u16 l=rd(A);pc=l|rd((A&0xff00)|((A+1)&255))<<8;return;} case 0x24:A=F8();q8=rd(A);p=(p&0x3d)|(q8&0xc0)|((a&q8)?0:2);return; case 0x2c:ABS();q8=rd(A);p=(p&0x3d)|(q8&0xc0)|((a&q8)?0:2);return;
 case 0x84:wr(F8(),y);return; case 0x94:wr((u8)(F8()+x),y);return; case 0x8c:ABS();wr(A,y);return; case 0xa0:y=F8();NZ(y);return; case 0xa4:y=rd(F8());NZ(y);return; case 0xb4:y=rd((u8)(F8()+x));NZ(y);return; case 0xac:ABS();y=rd(A);NZ(y);return; case 0xbc:ABS();y=rd(A+x);NZ(y);return; case 0xa2:x=F8();NZ(x);return;
 case 0xc0:cmp(y,F8());return; case 0xc4:cmp(y,rd(F8()));return; case 0xcc:ABS();cmp(y,rd(A));return; case 0xe0:cmp(x,F8());return; case 0xe4:cmp(x,rd(F8()));return; case 0xec:ABS();cmp(x,rd(A));return; }
 err=true; snprintf(msg,200,"bad code %02X at %04X",op,ip); }
