// The main board of Donkey Kong (arcade, US set 1) as a program: Z80, work, sprite and video memory, the sprite copy (DMA) and the interrupt at vertical blank, with the waits
// READ in Nintendo's drawing TKG4-13 (CPU and VIDEO sheets). The sound board is left out. This is a model written by us, not MAME and not a real machine.
// The time t counts CPU clocks from the start of vertical blank (0..50687 = 264 lines x 192).
//   video memory: an access to 7400-77FF (read or write) whose T2 begins outside a free place is held until the next free place. Free: the 40 lines of vertical blank,
//              and in every other line the 60 clocks with the dot counter H between 258 and 377 (of 384).
//   settings (environment), because paper does not fix them: XW extra clocks of the sprite copy over 8 per byte (default 2; 2 or 3 from the data sheets), NM first clock
//   at which the CPU sees the interrupt (1; 1 or 2), HV dot at which the line counter steps (304 in the drawing), PH clock of the frame at which reset ends (0),
//   VW=0 no waits at the video memory, RF=frame: up to it a simpler model (8 clocks per byte + 4, no waits).
//   CHANGE="FRAME VALUE" gives another stick and jump byte in that frame, for controls.
// usage: real ROMDIR MOVIE cycle A B N     plays frames 1..A, then frames A+1..B N times, and compares the complete state after each round with the one at A
//        real ROMDIR MOVIE hash STEP       hash of the memory every STEP frames
//        real ROMDIR MOVIE stat STEP       points, deaths and waits every STEP frames
//        real ROMDIR MOVIE draw FROM TO    what the beam shows, frame by frame
//        real ROMDIR MOVIE power FRAMES STEP FILL    how many different states the moment of reset can give
// The points it prints are 1,000,000 too many: when the game starts, the score of the demonstration falls to 0, and that is counted as one turn of the six digits.
// In the same way "deaths" counts 1 at frame 1,578, when the game sets up the screen; no life is lost there.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <map>
typedef uint8_t B; typedef uint16_t W;
struct Board {
  B mem[0x10000]; B A,F,Bc,C,D,E,H,L,A2,F2,B2,C2,D2,E2,H2,L2; W IX,IY,SP,PC; bool halted; B iff; long t; bool nmiOn,nmiWait; W da[4],dc[4]; bool half,drq; B stick,coin; long barrels,deaths; long points; int lastScore;
};
static Board b; static long FR=0,late=0; static int XWf();
enum { SF=0x80,ZF=0x40,YF=0x20,HF=0x10,XF=0x08,PF=0x04,NF=0x02,CF=0x01 };
static bool par(B v){ int n=0; while(v){ n^=1; v&=v-1; } return !n; }
static B rd0(W a){ if(a<0x4000) return b.mem[a]; if((a>=0x6000&&a<0x6C00)||(a>=0x7400&&a<0x7800)) return b.mem[a]; if(a>=0x7000&&a<0x7400) return b.mem[a]; if(a==0x7C00) return b.stick; if(a==0x7C80) return 0; if(a==0x7D00) return b.coin; if(a==0x7D80) return 0x80; if(a<0x6000) return 0; fprintf(stderr,"read %04x at %04x\n",a,b.PC); exit(3); }
static void wr0(W a,B v){ if(a>=0x6000&&a<0x6C00){ b.mem[a]=v; return; } if(a>=0x7000&&a<0x7800){ b.mem[a]=v; return; }
  if(a>=0x7800&&a<=0x7807){ int c=(a>>1)&3; W&r=(a&1)?b.dc[c]:b.da[c]; r=b.half?W((r&0x00FF)|(v<<8)):W((r&0xFF00)|v); b.half=!b.half; return; } if(a==0x7808){ b.half=false; return; }
  if(a==0x7D84){ b.nmiOn=v&1; if(!b.nmiOn) b.nmiWait=false; return; }
  if(a==0x7D85){ if((v&1)&&!b.drq){ int n=(b.dc[0]&0x3FFF)+1; for(int i=0;i<n;i++) b.mem[W(b.da[1]+i)]=b.mem[W(b.da[0]+i)]; b.t+=8L*n+XWf(); if(b.t>7680) late++; } b.drq=v&1; return; }
  if((a&0xFF00)==0x7C00||(a&0xFF00)==0x7D00) return; if(a<0x7000||a>=0x8000) return; fprintf(stderr,"write %04x at %04x\n",a,b.PC); exit(3); }
static int cyc,ws; static long totW=0,nW=0,nV=0; static int RF=0,XW=2,NM=1,HV=304,VW=1; static B disp[0x400];
static bool freeAt(long c){ c%=50688; if(c<7680) return true; int H=int((HV+1+2*((c-7680)%192))%384); return H>=258&&H<378; }
static void vw(W a){ if(a>=0x7400&&a<0x7800&&VW&&FR-1>=RF){ nV++; int k=0; while(!freeAt(b.t+cyc+1)) cyc++,k++; ws+=k; totW+=k; nW+=k>0; } }
static B rd(W a){ vw(a); cyc+=3; return rd0(a); } static void wr(W a,B v){ vw(a); cyc+=3; wr0(a,v); }
static B fetch(){ cyc+=3; return rd0(b.PC++); } static B opf(){ cyc+=4; return rd0(b.PC++); } static W fetch16(){ W l=fetch(); return l|(fetch()<<8); }
static int XWf(){ return FR-1<RF?4:XW; }
static void push(W v){ cyc++; wr(--b.SP,v>>8); wr(--b.SP,v&255); } static W pop(){ W l=rd(b.SP++); return l|(rd(b.SP++)<<8); }
static W HL(){ return b.H<<8|b.L; } static W BC(){ return b.Bc<<8|b.C; } static W DE(){ return b.D<<8|b.E; } static void sHL(W v){ b.H=v>>8; b.L=v; } static void sBC(W v){ b.Bc=v>>8; b.C=v; } static void sDE(W v){ b.D=v>>8; b.E=v; }
static B sz(B v){ return (v&(SF|YF|XF))|(v?0:ZF); }
static void add8(B v,int c){ int r=b.A+v+c; B q=r; b.F=sz(q)|((b.A^v^q)&HF)|(((~(b.A^v))&(b.A^q)&0x80)?PF:0)|(r>255?CF:0); b.A=q; }
static B sub8(B v,int c){ int r=b.A-v-c; B q=r; b.F=sz(q)|((b.A^v^q)&HF)|(((b.A^v)&(b.A^q)&0x80)?PF:0)|NF|(r<0?CF:0); return q; }
static void alu(int k,B v){ switch(k){ case 0: add8(v,0); break; case 1: add8(v,b.F&1); break; case 2: b.A=sub8(v,0); break; case 3: b.A=sub8(v,b.F&1); break; case 4: b.A&=v; b.F=sz(b.A)|HF|(par(b.A)?PF:0); break; case 5: b.A^=v; b.F=sz(b.A)|(par(b.A)?PF:0); break; case 6: b.A|=v; b.F=sz(b.A)|(par(b.A)?PF:0); break; default: sub8(v,0); b.F=(b.F&~(XF|YF))|(v&(XF|YF)); } }
static B inc8(B v){ cyc++; B r=v+1; b.F=(b.F&CF)|sz(r)|((r&15)?0:HF)|(r==0x80?PF:0); return r; } static B dec8(B v){ cyc++; B r=v-1; b.F=(b.F&CF)|sz(r)|((v&15)?0:HF)|(v==0x80?PF:0)|NF; return r; }
static bool cond(int k){ static const B M[4]={ZF,CF,PF,SF}; bool s=b.F&M[k>>1]; return (k&1)?s:!s; }
static B*reg(int k){ static B*const R[8]={&b.Bc,&b.C,&b.D,&b.E,&b.H,&b.L,0,&b.A}; return R[k]; }
static B shift(int k,B v){ B r; bool c; switch(k){ case 0: c=v>>7; r=v<<1|c; break; case 1: c=v&1; r=v>>1|c<<7; break; case 2: c=v>>7; r=v<<1|(b.F&1); break; case 3: c=v&1; r=v>>1|(b.F&1)<<7; break; case 4: c=v>>7; r=v<<1; break; case 5: c=v&1; r=v>>1|(v&0x80); break; case 6: c=v>>7; r=v<<1|1; break; default: c=v&1; r=v>>1; } b.F=sz(r)|(par(r)?PF:0)|(c?CF:0); return r; }
static W addw(W x,W y){ unsigned r=x+y; b.F=(b.F&(SF|ZF|PF))|((r>>8)&(YF|XF))|(((x^y^r)>>8)&HF)|(r>65535?CF:0); return r; }
static void die(int p,int o){ fprintf(stderr,"instruction %02x %02x at %04x is not modelled\n",p,o,b.PC); exit(3); }
static int cbop(B op,B v,B&out,bool&store){ cyc++; int k=op>>6,n=(op>>3)&7; store=true; if(k==0) out=shift(n,v); else if(k==1){ store=false; bool z=!(v>>n&1); b.F=(b.F&CF)|HF|(z?ZF|PF:0)|((n==7&&!z)?SF:0)|(v&(XF|YF)); } else if(k==2) out=v&~(1<<n); else out=v|(1<<n); return k; }
static int step1(){ B op=opf(); int x=op>>6,y=(op>>3)&7,z=op&7;
  if(op==0xCB){ B o=opf(); int r=o&7; B out; bool st; if(r==6){ int k=cbop(o,rd(HL()),out,st); if(st) wr(HL(),out); return k==1?12:15; } cbop(o,*reg(r),out,st); if(st) *reg(r)=out; return 8; }
  if(op==0xED){ B o=opf(); switch(o){ case 0xB0: case 0xA0: { B v=rd(HL()); wr(DE(),v); sHL(HL()+1); sDE(DE()+1); sBC(BC()-1); B n=v+b.A; b.F=(b.F&(SF|ZF|CF))|(BC()?PF:0)|(n&XF)|((n&2)?YF:0); if(o==0xB0&&BC()){ b.PC-=2; b.F=(b.F&~(XF|YF))|((b.PC>>8)&(XF|YF)); return 21; } return 16; }
      case 0xB1: case 0xA1: { B v=rd(HL()); B r=b.A-v; bool h=(b.A^v^r)&HF; B n=r-(h?1:0); sHL(HL()+1); sBC(BC()-1); b.F=(b.F&CF)|NF|(r&SF)|(r?0:ZF)|(h?HF:0)|(BC()?PF:0)|(n&XF)|((n&2)?YF:0); if(o==0xB1&&BC()&&r){ b.PC-=2; b.F=(b.F&~(XF|YF))|((b.PC>>8)&(XF|YF)); return 21; } return 16; }
      case 0x42: case 0x52: case 0x62: case 0x72: case 0x4A: case 0x5A: case 0x6A: case 0x7A: { W v=(o&0x30)==0?BC():(o&0x30)==0x10?DE():(o&0x30)==0x20?HL():b.SP,h=HL(); bool sb=!(o&8); int r=sb?h-v-(b.F&1):h+v+(b.F&1); W q=r; bool ov=sb?((h^v)&(h^q)&0x8000):(~(h^v)&(h^q)&0x8000); b.F=((q>>8)&(SF|YF|XF))|(q?0:ZF)|(((h^v^q)>>8)&HF)|(ov?PF:0)|(sb?NF:0)|((r<0||r>65535)?CF:0); sHL(q); return 15; }
      case 0x43: { W a=fetch16(); wr(a,b.C); wr(a+1,b.Bc); return 20; } case 0x53: { W a=fetch16(); wr(a,b.E); wr(a+1,b.D); return 20; } case 0x73: { W a=fetch16(); wr(a,b.SP); wr(a+1,b.SP>>8); return 20; }
      case 0x4B: { W a=fetch16(); b.C=rd(a); b.Bc=rd(a+1); return 20; } case 0x5B: { W a=fetch16(); b.E=rd(a); b.D=rd(a+1); return 20; } case 0x7B: { W a=fetch16(); b.SP=rd(a)|rd(a+1)<<8; return 20; }
      case 0x44: { B v=b.A; b.A=0; b.A=sub8(v,0); return 8; } case 0x56: case 0x46: case 0x5E: return 8; case 0x45: b.PC=pop(); return 14; default: die(op,o); } }
  if(op==0xDD||op==0xFD){ W&I=op==0xDD?b.IX:b.IY; B o=opf(); int X=o>>6,Y=(o>>3)&7,Z=o&7; auto ea=[&]{ W a=W(I+(int8_t)fetch()); cyc+=5; return a; };
      if(o==0xCB){ W a=ea(); cyc-=3; B q=fetch(); B out; bool st; if((q&7)!=6) die(op,o); int k=cbop(q,rd(a),out,st); if(st) wr(a,out); else b.F=(b.F&~(XF|YF))|((a>>8)&(XF|YF)); return k==1?20:23; }
      if(X==1&&(Y==6||Z==6)&&o!=0x76){ W a=ea(); if(Z==6) *reg(Y)=rd(a); else wr(a,*reg(Z)); return 19; } if(X==2&&Z==6){ alu(Y,rd(ea())); return 19; }
      switch(o){ case 0x21: I=fetch16(); return 14; case 0x22: { W a=fetch16(); wr(a,I); wr(a+1,I>>8); return 20; } case 0x2A: { W a=fetch16(); I=rd(a)|rd(a+1)<<8; return 20; } case 0x23: I++; return 10; case 0x2B: I--; return 10; case 0x34: { W a=ea(); wr(a,inc8(rd(a))); return 23; } case 0x35: { W a=ea(); wr(a,dec8(rd(a))); return 23; } case 0x36: { W a=ea(); cyc-=3; B n=fetch(); wr(a,n); return 19; }
        case 0x09: I=addw(I,BC()); return 15; case 0x19: I=addw(I,DE()); return 15; case 0x29: I=addw(I,I); return 15; case 0x39: I=addw(I,b.SP); return 15; case 0xE5: push(I); return 15; case 0xE1: I=pop(); return 14; case 0xE9: b.PC=I; return 8; case 0xE3: { W v=pop(); push(I); I=v; return 23; } case 0xF9: b.SP=I; return 10; default: die(op,o); } }
  if(x==1){ if(op==0x76){ b.halted=true; return 4; } if(z==6){ *reg(y)=rd(HL()); return 7; } if(y==6){ wr(HL(),*reg(z)); return 7; } *reg(y)=*reg(z); return 4; }
  if(x==2){ if(z==6){ alu(y,rd(HL())); return 7; } alu(y,*reg(z)); return 4; }
  if(x==0) switch(z){
    case 0: if(y==0) return 4; if(y==1){ B t=b.A; b.A=b.A2; b.A2=t; t=b.F; b.F=b.F2; b.F2=t; return 4; } { int8_t d=fetch(); if(y==2){ if(--b.Bc){ b.PC+=d; return 13; } return 8; } if(y==3||cond(y-4)){ b.PC+=d; return 12; } return 7; }
    case 1: if(y&1){ W v=y==1?BC():y==3?DE():y==5?HL():b.SP; sHL(addw(HL(),v)); return 11; } { W v=fetch16(); if(y==0) sBC(v); else if(y==2) sDE(v); else if(y==4) sHL(v); else b.SP=v; return 10; }
    case 2: switch(y){ case 0: wr(BC(),b.A); return 7; case 1: b.A=rd(BC()); return 7; case 2: wr(DE(),b.A); return 7; case 3: b.A=rd(DE()); return 7; case 4: { W a=fetch16(); wr(a,b.L); wr(a+1,b.H); return 16; } case 5: { W a=fetch16(); b.L=rd(a); b.H=rd(a+1); return 16; } case 6: wr(fetch16(),b.A); return 13; default: b.A=rd(fetch16()); return 13; }
    case 3: { int d=(y&1)?-1:1; if(y<2) sBC(BC()+d); else if(y<4) sDE(DE()+d); else if(y<6) sHL(HL()+d); else b.SP+=d; return 6; }
    case 4: if(y==6){ wr(HL(),inc8(rd(HL()))); return 11; } *reg(y)=inc8(*reg(y)); return 4;
    case 5: if(y==6){ wr(HL(),dec8(rd(HL()))); return 11; } *reg(y)=dec8(*reg(y)); return 4;
    case 6: { B v=fetch(); if(y==6){ wr(HL(),v); return 10; } *reg(y)=v; return 7; }
    default: { B a=b.A; switch(y){ case 0: b.A=a<<1|a>>7; b.F=(b.F&(SF|ZF|PF))|(b.A&(XF|YF))|(a>>7); break; case 1: b.A=a>>1|a<<7; b.F=(b.F&(SF|ZF|PF))|(b.A&(XF|YF))|(a&1); break; case 2: b.A=a<<1|(b.F&1); b.F=(b.F&(SF|ZF|PF))|(b.A&(XF|YF))|(a>>7); break; case 3: b.A=a>>1|(b.F&1)<<7; b.F=(b.F&(SF|ZF|PF))|(b.A&(XF|YF))|(a&1); break;
        case 4: { int c=0; bool cy=b.F&CF; if((b.F&HF)||(a&15)>9) c|=6; if(cy||a>0x99){ c|=0x60; cy=true; } B r=(b.F&NF)?a-c:a+c; b.F=sz(r)|(par(r)?PF:0)|((a^r)&HF)|(b.F&NF)|(cy?CF:0); b.A=r; break; }
        case 5: b.A=~a; b.F=(b.F&(SF|ZF|PF|CF))|HF|NF|(b.A&(XF|YF)); break; case 6: b.F=(b.F&(SF|ZF|PF))|CF|(a&(XF|YF)); break; default: b.F=(b.F&(SF|ZF|PF))|((b.F&CF)?HF:CF)|(a&(XF|YF)); } return 4; } }
  switch(z){ case 0: if(cond(y)){ b.PC=pop(); return 11; } return 5;
    case 1: if(!(y&1)){ W v=pop(); if(y==0) sBC(v); else if(y==2) sDE(v); else if(y==4) sHL(v); else { b.A=v>>8; b.F=v; } return 10; } if(y==1){ b.PC=pop(); return 10; } if(y==3){ B*p[6]={&b.Bc,&b.C,&b.D,&b.E,&b.H,&b.L},*q[6]={&b.B2,&b.C2,&b.D2,&b.E2,&b.H2,&b.L2}; for(int i=0;i<6;i++){ B t=*p[i]; *p[i]=*q[i]; *q[i]=t; } return 4; } if(y==5){ b.PC=HL(); return 4; } b.SP=HL(); return 6;
    case 2: { W a=fetch16(); if(cond(y)) b.PC=a; return 10; }
    case 3: if(y==0){ b.PC=fetch16(); return 10; } if(y==4){ W v=pop(); push(HL()); sHL(v); return 19; } if(y==5){ W h=HL(); sHL(DE()); sDE(h); return 4; } if(y==6||y==7){ b.iff=y==7; return 4; } die(op,0);
    case 4: { W a=fetch16(); if(cond(y)){ push(b.PC); b.PC=a; return 17; } return 10; }
    case 5: if(!(y&1)){ push(y==0?BC():y==2?DE():y==4?HL():W(b.A<<8|b.F)); return 11; } { W a=fetch16(); push(b.PC); b.PC=a; return 17; }
    case 6: alu(y,fetch()); return 7; default: push(b.PC); b.PC=y*8; return 11; } }
static int step(){ cyc=ws=0; W pc=b.PC; int T=step1()+ws; if(cyc>T+1){ fprintf(stderr,"clock check: %d > %d at %04x\n",cyc,T,pc); exit(3); } return T; }
static long idle=0;
static int br=2; static void show(){ while(br<30&&b.t>=7680+40+(br*8+4-16)*192){ int r=31-br; memcpy(disp+r*32,b.mem+0x7400+r*32,32); br++; } }
static void frame(B s,B c){ FR++; b.stick=s; b.coin=c; int tm=b.mem[0x62B1],al=b.mem[0x6200]; br=2; long E=FR-1<RF?50687:50688+NM; while(b.t<E){ if(b.nmiWait){ b.nmiWait=false; b.halted=false; push(b.PC); b.PC=0x66; b.t+=11; } if(b.halted){ b.t+=4; continue; } if(b.PC==0x02BD) idle++; b.t+=step(); show(); } b.t-=50688; if(b.nmiOn) b.nmiWait=true;
  if(b.mem[0x62B1]!=tm) b.barrels++; if(al&&!b.mem[0x6200]) b.deaths++; int sc=0; for(int i=2;i>=0;i--) sc=sc*100+(b.mem[0x60B2+i]>>4)*10+(b.mem[0x60B2+i]&15); int d=sc-b.lastScore; if(d<0) d+=1000000; b.points+=d; b.lastScore=sc; }
static std::string state(){ std::string s((char*)b.mem+0x6000,0xC00); s.append((char*)b.mem+0x7000,0x800); W r[]={W(b.A<<8|b.F),BC(),DE(),HL(),W(b.A2<<8|b.F2),W(b.B2<<8|b.C2),W(b.D2<<8|b.E2),W(b.H2<<8|b.L2),b.IX,b.IY,b.SP,b.PC,W(b.halted),b.iff,W(b.t),W(b.nmiOn),W(b.nmiWait),b.da[0],b.da[1],b.da[2],b.da[3],b.dc[0],b.dc[1],b.dc[2],b.dc[3],W(b.half),W(b.drq)}; s.append((char*)r,sizeof r); return s; }
int main(int c,char**v){ setbuf(stdout,0); auto en=[](const char*k,int&x){ if(getenv(k)) x=atoi(getenv(k)); }; en("RF",RF); en("XW",XW); en("NM",NM); en("HV",HV); en("VW",VW); int ph=0; en("PH",ph); b.t=ph; if(c<5) return 2; static const char*n[4]={"c_5et_g.bin","c_5ct_g.bin","c_5bt_g.bin","c_5at_g.bin"}; for(int i=0;i<4;i++){ FILE*f=fopen((std::string(v[1])+"/"+n[i]).c_str(),"rb"); if(!f||fread(b.mem+i*0x1000,1,0x1000,f)!=0x1000){ puts("no ROM"); return 2; } fclose(f); }
  b.SP=b.IX=b.IY=0xFFFF; b.A=b.F=0xFF; std::vector<B> mv; { FILE*f=fopen(v[2],"rb"); B q[2]; if(!f) return 2; while(fread(q,1,2,f)==2){ mv.push_back(q[0]); mv.push_back(q[1]); } fclose(f); } long N=mv.size()/2,cf=-1; int cv=0; if(getenv("CHANGE")) sscanf(getenv("CHANGE"),"%ld %d",&cf,&cv); long fn=0; auto play=[&](long i){ fn++; frame(fn==cf?B(cv):mv[2*i],mv[2*i+1]); };
  if(!strcmp(v[3],"hash")){ long st=atol(v[4]); uint64_t h=14695981039346656037ull; for(long i=0;i<N;i++){ play(i); for(int a=0x6000;a<0x6B00;a++) h=(h^b.mem[a])*1099511628211ull; for(int a=0x7400;a<0x7800;a++) h=(h^b.mem[a])*1099511628211ull; if((i+1)%st==0||i+1==N) printf("frame %ld hash %016llx points %ld\n",i+1,(unsigned long long)h,b.points); } return 0; }
  if(!strcmp(v[3],"draw")){ long X=atol(v[4]),Y=atol(v[5]); for(long i=0;i<N&&i<=Y;i++){ play(i); if(i<X) continue; printf("frame %ld t %ld\n",i,b.t); for(int y=0;y<32;y++){ for(int r=29;r>=2;r--){ int q=disp[r*32+y]; printf("%c",q==0x10?' ':(q>=0xB0?(q>=0xC0&&q<=0xC7?'H':'='):'.')); } puts("|"); } } return 0; }
  if(!strcmp(v[3],"stat")){ long st=atol(v[4]),d=0; long pv=0,pw=0,pi=0; for(long i=0;i<N;i++){ play(i); if((i+1)%st==0||b.deaths!=d){ printf("frame %ld points %ld deaths %ld video accesses %ld waited clocks %ld idle rounds %ld late copies %ld screen %d\n",i+1,b.points,b.deaths,nV-pv,totW-pw,idle-pi,late,b.mem[0x6227]); pv=nV; pw=totW; pi=idle; if(b.deaths>d+2||b.deaths>5) return 0; d=b.deaths; } } return 0; }
  if(!strcmp(v[3],"power")){ // power FRAMES STEP FILL : reset ends at every STEP-th clock of a frame, RAM and registers start with noise if FILL>0; counts the states after FRAMES frames without input
    int n=atoi(v[4]),st=atoi(v[5]),fill=atoi(v[6]); Board z=b; std::map<uint64_t,int> all,ram,first; for(int p=0;p<50688;p+=st){ b=z; b.t=p; if(fill){ uint32_t q=fill*2654435761u; auto rn=[&]{ q^=q<<13; q^=q>>17; q^=q<<5; return B(q>>8); };
        for(int a=0x6000;a<0x7800;a++) if(a<0x6C00||a>=0x7000) b.mem[a]=rn(); b.A=rn(); b.F=rn(); b.Bc=rn(); b.C=rn(); b.D=rn(); b.E=rn(); b.H=rn(); b.L=rn(); b.IX=rn()*257; b.IY=rn()*255; b.A2=rn(); b.B2=rn(); b.C2=rn(); b.D2=rn(); }
      for(int i=0;i<n;i++) frame(0,0); std::string s=state(); uint64_t h=14695981039346656037ull,g=h; for(size_t i=0;i<s.size();i++){ h=(h^B(s[i]))*1099511628211ull; if(i<0xAF0) g=(g^B(s[i]))*1099511628211ull; } if(!all[h]++) first[h]=p; ram[g]++; }
    printf("%d power-on moments: %zu complete states, %zu states of 6000-6AEF; after the last one 6018-601A = %02x %02x %02x\n",(50687/st)+1,all.size(),ram.size(),b.mem[0x6018],b.mem[0x6019],b.mem[0x601A]); uint64_t bh=0; int bc=0; for(auto&q:all) if(q.second>bc) bc=q.second,bh=q.first; printf("most common state: %d of these moments, for example PH=%d\n",bc,first[bh]); return 0; }
  long X=atol(v[4]),Y=atol(v[5]); int laps=atoi(v[6]); if(Y>N||X>=Y) return 2; for(long i=0;i<X;i++) play(i); std::string s0=state(); long p0=b.points,b0=b.barrels,d0=b.deaths; printf("state at frame %ld taken: points %ld, timer %d, lives %d\n",X,p0,b.mem[0x62B1],b.mem[0x6228]); int good=0;
  for(int l=1;l<=laps;l++){ for(long i=X;i<Y;i++) play(i); std::string s=state(); int df=0; for(size_t i=0;i<s.size();i++) if(s[i]!=s0[i]){ if(df++<8) printf("   differs at byte %zu%s\n",i,i<0xC00?" (6000+)":i<0x1400?" (7000+)":" (registers)"); } printf("lap %d, frame %ld: %s, points +%ld, timer steps %ld, deaths %ld, screen %d, mode %02x\n",l,fn,df?"NOT the same state":"the same complete state",b.points-p0,b.barrels-b0,b.deaths-d0,b.mem[0x6227],b.mem[0x600A]); good+=!df; p0=b.points; }
  printf("%d of %d laps came back to the same state\n",good,laps); return good!=laps; }
