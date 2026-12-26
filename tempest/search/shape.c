// shape: branch search on the exact engine: make the nine code spikes by play only. usage: shape START.txt SEED SECONDS OUT
#include "core.h"
#include "load.h"
#include <math.h>
#include <time.h>
#define IRQ 6144
#define GF (9*IRQ)
#define R(a) (s->ram[a])
typedef struct { u64 lastd; u64 ce; int cl,ct; int kind; int l; int k; u64 ax; int need; u64 tn; float avoid,near,jit,steer,raise,early; int hold; u64 lastg; } Pol;
typedef struct { S s; Pol p; int set; int dying; int len; float v; int lev; u32 sig; u8 in[7000]; } Node;
static u8 T[16]; static int W0[16],W1[16];
static u8 SETS[600][9]; static int nset;
static void useset(int i){ for(int l=7;l<16;l++){ T[l]=SETS[i][l-7]; W0[l]=W1[l]=0; if(T[l]>=0x30&&T[l]%9==0x1e%9){ W0[l]=T[l]-13; W1[l]=T[l]-5; } } }
static u64 rs; static u32 rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs>>16; } static float rf(void){ return (rnd()&0xffffff)/16777216.0f; }
static int H(const S*s,int l){ int h=R(0x3ac+l); return h?h:255; }
static int idle(const S*s){ return (s->pc>=0xc7a7&&s->pc<=0xc7ac)||R(0x53)>=3; }
static u64 nextg(const S*s){ int k=8-R(0x53); if(k<0)k=0; return s->e_irq+(u64)k*IRQ; }
static u64 nowc(const S*s){ return s->e_frm-25200; }
static int spin(const S*s,int l){ for(int i=0;i<7;i++) if(R(0x2df+i)&&(R(0x283+i)&7)==3&&!(R(0x28a+i)&0x80)&&(R(0x2b9+i)&15)==l) return 1; return 0; }
static int done(const S*s,int l){ return l>=7&&R(0x3ac+l)==T[l]&&!spin(s,l); }
static int match(int l,int y){ return y==T[l]||(W0[l]&&y>=W0[l]&&y<=W1[l]); }
#define V32 1320
#define V44 1232
#define WB 0x2b
static u8 KA[256],KB[256];
static void kreach(int v,u8*k){ for(int lo=0;lo<256;lo+=8) for(int n=1;n<60;n++){ int p=0xf000+lo-v*n; if(p<0x2000) break; k[p>>8]=1; } }
static int stageB(const S*s){ return (0x10000-(R(0x168)<<8|R(0x163)))==V44; }
static int excl(const S*s){ for(int l=7;l<16;l++) if(!done(s,l)&&!KB[T[l]]&&!W0[l]) return 0; return 1; } // everything that needs wave 32 is finished
static float nearv(const S*s,int*n){ float c=0; int B=stageB(s); *n=0; for(int l=7;l<16;l++){ int h=H(s,l); if(done(s,l)){ ++*n; continue; } if(!W0[l]&&B&&!KB[T[l]]){ c+=8; continue; }
  if(W0[l]&&h>=W0[l]&&h<=W1[l]&&!spin(s,l)) c+=.2f; else if(h>T[l]) c+=1; else c+=1+(T[l]-h)/90.0f; }
 if(!B){ if(!excl(s)) c+=1; else if(R(0x46)!=WB) c+=.5f; } return c; }
static int nine(const S*s){ if(!stageB(s)||R(0x42)<0x18) return 0; for(int l=7;l<16;l++) if(R(0x3ac+l)!=T[l]) return 0; return 1; }
static int gooddig(const S*s){ int d=R(0x40); return d>=0x60&&d<=0x96; }
static int level(const S*s){ int n; nearv(s,&n); if(stageB(s)) n+=5; else if(R(0x46)==WB&&excl(s)) n+=3; return n; }
static int inlane(const S*s,int l){ for(int i=0;i<7;i++) if(R(0x2df+i)){ int a=R(0x2b9+i)&15,t=R(0x283+i)&7; if(a==l||(t!=3&&(((a+1)&15)==l||((a-1)&15)==l))) return 1; } return 0; }
static int shots(const S*s,int l){ int n=0; for(int i=0;i<8;i++) if(R(0x2d3+i)&&(l<0||(R(0x2ad+i)&15)==l)) n++; return n; }
static int spd(const S*s){ return (int)(R(0x168)<<8|R(0x163))-0x10000; }
static int hits(const S*s,int p,int l,int*yy){ int v=spd(s); for(int n=1;n<60;n++){ p+=v; int y=p>>8; if(y<0x20) return 0; if(match(l,y)){ *yy=y; return n; } } return 0; }
static int firefor(int n,int t){ for(int k=2;k<40;k++){ int q=0x19+9*k; if(q>t-9&&q<t) return n-k; } for(int k=2;k<40;k++) if(0x19+9*k==t) return n-k; return -1; }
static int dd(int a,int b){ return ((a-b+128)&255)-128; }
static int posn(const S*s,int kn){ int q=(kn-R(0x52))&15; if(q>=8) q-=16; return (R(0x51)-R(0x50)-q)&255; }
static int book(const S*s,Pol*p,int pos,int l,int go,int kind){ int k=l*16+8; if(abs(dd(k,pos))/14>go-1||go<2) return 0; p->kind=kind; p->l=l; p->k=k; p->ax=nextg(s)+(u64)(go-1)*GF; p->need=0; p->tn=0; return 1; }
#define GO(l) ((abs(dd((l)*16+8,pos))+13)/14+2)
static void plan(const S*s,Pol*p,int pos){
 int v=spd(s),bg=0,bl=0,bn=0,busy=99;
 for(int i=0;i<7;i++){ int y=R(0x2df+i); if(!y||(R(0x283+i)&7)!=3||(R(0x28a+i)&0x80)) continue; int l=R(0x2b9+i)&15; if(l<7||done(s,l)||H(s,l)<=T[l]||shots(s,l)) continue; int t,n=hits(s,y<<8|R(0x29f+i),l,&t); if(!n) continue; int go=firefor(n,t); if(go>=2&&(!bg||go<bg)){ bg=go; bl=l; bn=n; } }
 { int mx=0,ml=0,c=0; for(int l=0;l<16;l++){ int h=H(s,l); if(h>mx){ mx=h; ml=l; c=1; } else if(h==mx) c++; } // a spiker that will turn takes the single highest lane
  if(c==1&&ml>=7&&!done(s,ml)&&mx>T[ml]&&!shots(s,ml)) for(int i=0;i<7;i++){ int y=R(0x2df+i); if(!y||(R(0x283+i)&7)!=3||!(R(0x28a+i)&0x80)) continue; int q=y<<8|R(0x29f+i),n=0; while(q>>8<0xf2&&n<60){ q-=v; n++; } int t,n2=hits(s,0xf000|(q&255),ml,&t); if(!n2) continue; int go=firefor(n+n2,t); if(go>=2&&(!bg||go<bg)){ bg=go; bl=ml; bn=n+n2; } } }
 if(bg){ int w=abs(dd(bl*16+8,pos))/14; if(bg<=8+w&&book(s,p,pos,bl,bg,1)){ p->tn=nextg(s)+(u64)(bn-1)*GF; p->ce=p->tn+2*GF; p->cl=bl; p->ct=T[bl]; return; } busy=bg-w; if(busy<6) return; }
 for(int l=7;l<16;l++){ int h=H(s,l); if(W0[l]&&h>=W0[l]&&h<=W1[l]&&!shots(s,l)&&!inlane(s,l)){ int go=GO(l); if(go<busy&&book(s,p,pos,l,go,2)) return; } }
 if(rf()<p->steer) for(int i=0;i<7;i++){ int y=R(0x2df+i); if(!y||(R(0x283+i)&7)!=3||!(R(0x28a+i)&0x80)) continue; int q=y<<8|R(0x29f+i),n=0; while(q>>8<0xf2&&n<60){ q-=v; n++; } q=0xf000|(q&255); int want=-1,mx=0,cnt=0,t; for(int l=0;l<16;l++) if(H(s,l)>mx) mx=H(s,l);
   for(int l=7;l<16;l++) if(!done(s,l)&&hits(s,q,l,&t)&&(want<0||H(s,l)>H(s,want))) want=l;
   if(want<0) for(int l=0;l<7;l++) if(want<0||H(s,l)+(l>=2&&l<=4&&H(s,l)>0x40?20:0)>H(s,want)) want=l;
   for(int l=0;l<16;l++) if(H(s,l)==mx) cnt++;
   if(H(s,want)<mx||cnt>1){ int go=GO(want); if(H(s,want)<0xef&&go+(H(s,want)-0x19)/9<n&&go<busy&&shots(s,want)<=2&&!inlane(s,want)&&book(s,p,pos,want,go,3)) return; } }
 if(rf()<p->raise) for(int j=0,l=7+rnd()%9;j<9;j++,l=l==15?7:l+1) if(!done(s,l)&&H(s,l)<T[l]&&!inlane(s,l)&&shots(s,l)<=3&&!(W0[l]&&H(s,l)>=W0[l])){ int go=GO(l); if(go<busy&&go<=5&&book(s,p,pos,l,go,4)) return; }
}
static int decide(const S*s,Pol*p,int pos,int*stp){ // survival play, ported from bot.lua
 int me=R(0x200)&15,tgt=me; float dang[16]={0},bs=-1e9;
 for(int i=8;i<12;i++){ int c=R(0x2d3+i); if(c&&c<p->avoid) dang[R(0x2ad+i)&15]+=100+(0x40-c); }
 for(int i=0;i<7;i++){ int h=R(0x2df+i); if(!h) continue; int l=R(0x2b9+i)&15,ty=R(0x283+i)&7,mv=R(0x283+i)&0x80; int d=abs(((l-me+8)&15)-8); float c=(0x100-h)-d*(6+p->near);
  if(ty==3) c-=60; if(ty==4){ c-=90; if(h<0x30){ dang[l]+=150; dang[(l+1)&15]+=80; } }
  if(ty==1&&h<R(0x157)){ dang[l]+=60; c-=40; }
  if(h<=0x12&&ty!=4){ dang[l]+=mv?60:120; c-=d<=1?0:60; if(d==1){ l=me; c+=200; } else if(d==0){ l=(me+((R(0x283+i)&0x40)?-1:1))&15; c+=200; } }
  if(c>bs){ bs=c; tgt=l; } }
 if(bs==-1e9f) tgt=me;
 if(dang[tgt]>=100||dang[me]>=100){ float b2=1e9; int t0=tgt; for(int l=0;l<16;l++){ float c=dang[l]*3+abs(((l-me+8)&15)-8)*30+abs(((l-t0+8)&15)-8)*5; if(c<b2){ b2=c; tgt=l; } } }
 int use=0,lh=H(s,me); for(int i=0;i<7;i++){ int h=R(0x2df+i); if(!h) continue; int l=R(0x2b9+i)&15,ty=R(0x283+i)&7; if(l==me||(ty!=3&&(((l+1)&15)==me||((l-1)&15)==me)&&h<0x60)){ if(ty==3) use|=1; else if(h<lh+14) use|=1; } }
 for(int i=8;i<12;i++) if(R(0x2d3+i)&&(R(0x2ad+i)&15)==me) use=1;
 int d=dd(tgt*16+8,pos); *stp=abs(d)>5?(d>0?(d<7?d:7):(d>-7?d:-7)):0; if(rf()<p->jit) *stp=(int)(rnd()%7)-3; return use; }
static void newpol(Pol*p){ memset(p,0,sizeof*p); p->avoid=0x28+rf()*0x20; p->near=rf()*6; p->jit=rf()*.08f; p->steer=rf()<.7f?1:rf(); p->raise=rf()*.8f; p->early=rf(); p->hold=rnd()%5; }
static void act(const S*s,Pol*p,int*kn,int*fire){ // one decision per video frame
 int pos=posn(s,*kn),stp=0,fi; u64 t=nowc(s); int id=idle(s);
 if(p->kind&&t+31000>p->ax) p->kind=0;
 if(id&&nextg(s)!=p->lastg){ p->lastg=nextg(s); if(!p->kind) plan(s,p,pos);
  if(p->kind==1){ int ys[4],n=0; for(int i=8;i<12;i++) if(R(0x2d3+i)&&(R(0x2ad+i)&15)==p->l) ys[n++]=R(0x2d3+i); for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(ys[j]>ys[i]){ int q=ys[i]; ys[i]=ys[j]; ys[j]=q; }
   int nd=0; int g=(int)((p->ax-nextg(s))/GF)+1; for(int i=0;i<n;i++){ int k=nd+1; if(ys[i]-5.4f*(g-k)>0x20) nd=k; } p->need=nd; } }
 int A=!stageB(s)&&R(0x42)>=0x18&&excl(s)&&R(0x46)<WB, at46=A&&R(0x40)==0x46;
 if(A&&id&&!p->kind&&nextg(s)==p->lastg&&p->lastd!=nextg(s)){ p->lastd=nextg(s); int l=rnd()%7; for(int j=0;j<7;j++,l=l==6?0:l+1){ if(inlane(s,l)&&!at46) continue; int h=H(s,l),k=(h-0x19+8)/9; if(at46){ int go=WB-R(0x46)+1-k; if(go>=2&&book(s,p,pos,l,go,5)) break; } else if(h<0x80&&rf()<.7f&&book(s,p,pos,l,GO(l)+(rnd()&1),6)) break; } }
 fi=decide(s,p,pos,&stp); int me=R(0x200)&15; if(at46||(!stageB(s)&&R(0x46)==WB)) fi=0; if(!stageB(s)&&R(0x46)==WB){ stp=(int)(rnd()%15)-7; }
 if(p->kind){ int g=(int)(((s64)(p->ax-t))/GF); int d=dd(p->k,pos); int close=g<=2+p->need;
  if(close||abs(d)/14>g-3){ stp=d>8?8:d<-7?-7:d; }
  if(close||me==p->l) fi=0;
  for(int k=0;k<=p->need;k++){ s64 e=(s64)(p->ax-(u64)k*GF-t); if(e>=31000&&e<56200) { fi=2; } } }
 if(fi==1&&done(s,me)) fi=0;
 if(fi==1){ if(me>=7){ int ok=0; if(!shots(s,me)) for(int i=0;i<7;i++){ int y=R(0x2df+i); if(y&&(R(0x2b9+i)&15)==me&&(R(0x283+i)&7)!=3&&y>0x10&&y<H(s,me)-24) ok=1; } if(!ok&&!done(s,me)&&H(s,me)>=T[me]&&rf()<p->early*.3f) ok=1; fi=ok; } }
 if(p->hold>0){ p->hold--; if(!p->kind){ fi=0; stp=(int)(rnd()%15)-7; } }
 if(nine(s)&&gooddig(s)){ fi=0; if(rnd()&1) stp=(int)(rnd()%15)-7; }
 *kn=(*kn-stp)&15; *fire=fi?1:0; }
static float LC=1.0f;
static int pickset(const S*s,int old){ int bn=-1,b=old,c=0; float bc=99; for(int i=0;i<nset;i++){ useset(i); int n; float v=nearv(s,&n); v=(float)((int)(v*2+rf()*1.5f)); if(n>bn||(n==bn&&v<bc)){ bn=n; bc=v; b=i; c=1; } else if(n==bn&&v==bc&&rnd()%++c==0) b=i; } return b; }
#define NL 15
#define CAP 160
static Node*pool[NL][CAP]; static int cnt[NL]; static long segs,frames,deaths,hitok[256],hitno[256];
static int alive(const S*s){ int n=0; for(int i=0;i<7;i++) if(R(0x2df+i)) n++; return n; }
#define MINL 3
static int bad(const S*s,int*dy){ if(s->dead||R(0x455)!=3||R(0x46)<0x1f||R(0x46)>WB||R(1)||R(0x48)<MINL-(*dy?1:0)) return 1;
 if(R(0x201)>=0x80){ if(R(0x48)<=MINL&&!*dy) return 1; *dy=1; return 0; }
 if(*dy){ if(R(0)==4){ *dy=0; if(R(0x46)!=0x1f&&R(0x46)!=WB) return 1; } return 0; }
 if(R(0)!=4) return 2; if(R(0x42)>=0x18){ int d=R(0x40); if(d<=2||d==5||d==9) return 2; } return 0; }
static float value(const S*s,int*lev){ float c=nearv(s,lev); int nd=*lev; *lev=level(s); float e=R(0x3ab)+alive(s); float v=e-1.3f*c; int mx=0,md=0; for(int l=0;l<16;l++){ int h=H(s,l); if(h>mx) mx=h; if(done(s,l)&&h>md) md=h; } if(md>=mx) v-=1.0f; v+=0.004f*(mx-md); if(e<4+0.8f*(9-nd)) v-=5; if(R(0x42)>=0x18){ int d=R(0x40); if(d<0x10) v-=1.5f; else if((d>=0x50&&d<=0x59)||d>=0x96) v-=.8f; }
 { int q=6-R(0x48); if(q>0) v-=LC*q; } return v; }
static void insert(Node*n){ n->v=value(&n->s,&n->lev); const S*s=&n->s; u32 h=0; for(int l=0;l<16;l++) h=h*31+R(0x3ac+l); h=h*31+R(0x3ab)+alive(s); n->sig=h; int L=n->lev,w=-1; for(int i=0;i<cnt[L];i++) if(pool[L][i]->sig==h){ if(rnd()&1) *pool[L][i]=*n; return; }
 if(cnt[L]<CAP){ pool[L][cnt[L]]=malloc(sizeof(Node)); *pool[L][cnt[L]++]=*n; return; }
 for(int i=0;i<CAP;i++) if(w<0||pool[L][i]->v<pool[L][w]->v) w=i; if(n->v>pool[L][w]->v) *pool[L][w]=*n; }
static void save(Node*n,u8*m,int nm,const char*fn){ FILE*f=fopen(fn,"w"); for(int i=0;i<nm;i++) fprintf(f,"%c%X\n",'0'+m[2*i],m[2*i+1]); for(int i=0;i<n->len;i++) fprintf(f,"%c%X\n",'0'+(n->in[i]>>4),n->in[i]&15); fclose(f); }
int main(int ac,char**av){ load_all(getenv("ROMDIR")?getenv("ROMDIR"):"local"); int nm; u8*m=load_movie(av[1],&nm); rs=atoi(av[2])*7919u+12345; int secs=atoi(av[3]); { const char*g=getenv("GOALSET"); if(g){ char*q=(char*)g; for(int l=0;l<9;l++) SETS[0][l]=strtol(q,&q,16); nset=1; } else { FILE*f=fopen(getenv("SETS")?getenv("SETS"):"goal_3244.txt","r"); char b[128]; while(fgets(b,128,f)&&nset<600){ char*q=b; for(int l=0;l<9;l++) SETS[nset][l]=strtol(q,&q,16); nset++; } fclose(f); } printf("%d sets\n",nset); }
 kreach(V32,KA); kreach(V44,KB); static Node n; power_on(&n.s); for(int i=0;i<nm&&!n.s.dead;i++){ n.s.in_b=m[2*i]; n.s.in_k=m[2*i+1]; run(&n.s); } newpol(&n.p); n.set=rnd()%nset; useset(n.set); insert(&n);
 for(int a=5;a<ac;a++){ int k; u8*q=load_movie(av[a],&k); if(k<=nm||memcmp(q,m,2*nm)||k-nm>6900){ printf("skip %s\n",av[a]); free(q); continue; } static Node e; power_on(&e.s); for(int i=0;i<k&&!e.s.dead;i++){ e.s.in_b=q[2*i]; e.s.in_k=q[2*i+1]; run(&e.s); } e.len=k-nm; for(int i=nm;i<k;i++) e.in[i-nm]=q[2*i]<<4|q[2*i+1]; e.s.pend_b=q[2*k-2]; e.s.knob=q[2*k-1]; newpol(&e.p); e.set=pickset(&e.s,0); useset(e.set); e.dying=0; insert(&e); printf("start %s level %d v %.1f\n",av[a],e.lev,e.v); free(q); }
 int best=-1; float bv=-99; time_t t0=time(0),tl=t0;
 while(time(0)-t0<secs){ int top=NL-1; while(!cnt[top]) top--; int L=top; while(L>0&&rf()<.4f) L--; while(!cnt[L]) L++;
  int a=rnd()%cnt[L],b=rnd()%cnt[L]; if(pool[L][b]->v>pool[L][a]->v) a=b; b=rnd()%cnt[L]; if(pool[L][b]->v>pool[L][a]->v) a=b;
  n=*pool[L][a]; if(rf()<.5f) n.set=pickset(&n.s,n.set); useset(n.set); if(rf()<.8f){ Pol q=n.p; newpol(&n.p); if(rf()<.7f){ n.p.kind=q.kind; n.p.l=q.l; n.p.k=q.k; n.p.ax=q.ax; n.p.need=q.need; n.p.tn=q.tn; n.p.lastg=q.lastg; n.p.hold=0; } }
  int lim=60+rnd()%300; int l0,retry=0; l0=level(&n.s); segs++; static Node bk[16]; int nb=0;
  for(int i=0;i<lim;i++){
   if(i%25==0){ if(nb==16){ memmove(bk,bk+8,8*sizeof(Node)); nb=8; } bk[nb++]=n; }
   // advance to the next frame event, then choose the input that is applied at that event (one movie line per event)
   n.s.in_b=n.s.pend_b; n.s.in_k=n.s.knob; run(&n.s); frames++; int wd=n.dying; int q=bad(&n.s,&n.dying);
   if(!q&&n.dying&&!wd&&!(nine(&n.s)&&gooddig(&n.s))&&!(n.s.ram[0x46]==WB&&!stageB(&n.s))&&(n.s.ram[0x46]!=0x1f&&!stageB(&n.s)||rf()>.2f||n.lev<2)) q=3;      // a lost life: mostly step back, sometimes go on with it
   if(q){ deaths++; if(++retry>14) break; int back=1+rnd()%(retry<5?2:4); while(back-->0&&nb>1) nb--; n=bk[nb-1]; newpol(&n.p); int lv=level(&n.s); if(lv<l0) l0=lv; i=i/25*25; continue; }
   if(!q&&wd&&!n.dying&&nine(&n.s)&&gooddig(&n.s)){ static int nr=0; static u32 lh=0; int e=n.s.ram[0x3ab]; u32 hh=n.s.frame*64+n.s.ram[0x40]; if(e>=3&&nr<150&&hh!=lh&&(lh=hh,1)){ n.s.pend_b=0; n.in[n.len++]=n.s.knob; char fn[300]; snprintf(fn,300,"%s.r%d",av[4],nr++); save(&n,m,nm,fn); printf("READY f%d digits %02X enemies %d lives %02X score %02X%02X%02X\n",n.s.frame,n.s.ram[0x40],e,n.s.ram[0x48],n.s.ram[0x42],n.s.ram[0x41],n.s.ram[0x40]); fflush(stdout); break; } }
   if(n.dying){ if(n.len>=6990) break; n.s.pend_b=0; n.in[n.len++]=n.s.knob; i--; memset(&n.p.kind,0,4); if(i>=0&&i%25==0&&0) ; if(wd==0) n.p.kind=0; static int guard; if(wd) guard++; else guard=0; if(guard>900) break; continue; }
   int kn=n.s.knob,fi; act(&n.s,&n.p,&kn,&fi); n.s.pend_b=fi*4; n.s.knob=kn; if(n.len>=6990) break; n.in[n.len++]=(u8)((fi*4)<<4|kn);
   if(n.p.ce&&n.s.e_frm-25200>n.p.ce&&idle(&n.s)){ n.p.ce=0; if(match(n.p.cl,n.s.ram[0x3ac+n.p.cl])&&!spin(&n.s,n.p.cl)) hitok[n.p.ct]++; else hitno[n.p.ct]++; }
   if(idle(&n.s)){ int lv=level(&n.s); if(lv>l0){ insert(&n); l0=lv; } else if(i%60==59) insert(&n);
    { static int nb=0; static int was=0; int B=stageB(&n.s)&&!n.dying&&n.s.ram[0x201]<0x80&&n.s.ram[0]==4; if(B&&nb<6&&!stageB(&pool[L][a]->s)&&was!=segs){ was=segs; char fn[300]; snprintf(fn,300,"%s.b%d",av[4],nb++); save(&n,m,nm,fn); printf("WAVE 44 f%d level %d lives %02X\n",n.s.frame,lv,n.s.ram[0x48]); fflush(stdout); } }
    if(lv==14&&(best<9||n.v>bv)){ best=9; bv=n.v; save(&n,m,nm,av[4]); printf("NINE f%d v %.1f\n",n.s.frame,n.v); fflush(stdout); } } }
  if(time(0)-tl>=10){ tl=time(0); printf("%lds segs %ld frames %ldk deaths %ld |",(long)(tl-t0),segs,frames/1000,deaths); for(int l=0;l<NL;l++){ float x=-99; for(int i=0;i<cnt[l];i++) if(pool[l][i]->v>x) x=pool[l][i]->v; if(cnt[l]) printf(" %d:%d(%.1f)",l,cnt[l],x); } printf("\n"); fflush(stdout); } }
 printf("kills planned ok/failed:"); for(int i=0;i<256;i++) if(hitok[i]+hitno[i]) printf(" %02X:%ld/%ld",i,hitok[i],hitno[i]); printf("\n");
 int top=NL-1; while(!cnt[top]) top--; int b=0; for(int i=0;i<cnt[top];i++) if(pool[top][i]->v>pool[top][b]->v) b=i; Node*q=pool[top][b]; useset(q->set); const S*s=&q->s; printf("best level %d v %.1f f%d wave %02X lives %d nymphs %d alive %d score %02X%02X%02X |",top,q->v,s->frame,R(0x46),R(0x48),R(0x3ab),alive(s),R(0x42),R(0x41),R(0x40)); for(int l=0;l<16;l++) printf(" %02X%s",R(0x3ac+l),done(s,l)?"*":""); printf("\n"); if(best<9) save(q,m,nm,av[4]);
 for(int L=top,k=0;L>=0&&L>=top-1;L--) for(int j=0;j<8;j++){ int b=-1; for(int i=0;i<cnt[L];i++) if(pool[L][i]->v>-50&&(b<0||pool[L][i]->v>pool[L][b]->v)) b=i; if(b<0) break; char fn[300]; snprintf(fn,300,"%s.%d",av[4],k++); save(pool[L][b],m,nm,fn); pool[L][b]->v=-99; } }
