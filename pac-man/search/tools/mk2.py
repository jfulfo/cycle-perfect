# makes src/multigame2.c (several events on one level) from src/multigame.c
s=open('src/multigame.c').read()
a=s.index("static int EVD[260]"); b=s.index("int main(")
new='''typedef struct { int L,d,off; char k; int kr; K KR[40]; long hits; int best; } EVT; static EVT EV[40]; static int nev,stopl=256; char*OUTF;
static SRC*src(int L){ return AS[L]?AS[L]:&P; }
static void start(int W,int G){ while(w<W) st(0,0); for(int i=0;i<8;i++) st(COIN1,0); for(int i=0;i<G;i++) st(0,0); for(int i=0;i<8;i++) st(0,START1); int k=0; while(!play(&m)&&k++<3000) st(0,0); total=pm_score(&m,0); }
// rest of level L from input p of its source on; t0 = points at the start of the level
static int rest(int L,int p,long t0){ SRC*s=src(L); int l0=MB(&m,0x4E14); for(int i=s->S[L]+p;i<s->E[L];i++) st(s->b[i][0]&15,0); int k=0; while(!play(&m)&&k++<4000) st(0,0); long d=total-t0; int V=s->V[L]; if(V){ long r=d-V; int ok=0; for(int g=0;g<3;g++) for(int e=0;e<3;e++) ok|=r==9800*g+200*e||r==10000*g||r==-9800*g; if(!ok){ printf("  level %d: %+ld points, the source has %+d\\n",L,d,V); return 0; } } return MB(&m,0x4E13)==L&&MB(&m,0x4E14)>=l0; }
static int nrest,quit; static int solve(int e,int L,int p,long t0){ static const u8 J[5]={J_U,J_L,J_R,J_D,0}; int G=getenv("GIVEUP")?atoi(getenv("GIVEUP")):0; int T_=e<nev?EV[e].L:EV[nev-1].L+1;
  while(L<T_){ if(!rest(L,p,t0)){ printf("  level %d: play differs\\n",L); if(G&&++nrest>=G) quit=1; return 0; } L++; p=0; t0=total; } if(e>=nev) return 1;
  EVT*x=&EV[e]; SRC*s=src(L); int S=s->S[L],off=x->off; if(!x->kr){ M*q=malloc(sizeof(M)); *q=m; for(int i=p;i<off+30;i++){ pm_step(q,s->b[S+i][0]&15,0); if(i>=off+4) x->KR[i-off]=key(q); } free(q); x->kr=1; printf("level %d event %d: %ld points at entry %d\\n",L,e+1,total,w); }
  for(int i=p;i<off-2;i++) st(s->b[S+i][0]&15,0); M*ps=malloc(sizeof(M)),*q=malloc(sizeof(M)); *ps=m; int w8=w,seen=0,okk=0; long t8=total; int Ts[125];
  for(int a=0;a<125&&!okk&&!quit;a++){ *q=*ps; int s3[3]={J[a/25],J[a/5%5],J[a%5]}; pm_step(q,s3[0],0); pm_step(q,s3[1],0); int s0=pm_score(q,0); pm_in(q,s3[2],0); frame(q); int t=T,i; if(t>x->best) x->best=t; for(i=off+1;i<off+4;i++) pm_step(q,s3[2],0); int ds=pm_score(q,0)-s0; if(ds<-500000) ds+=1000000; int good=x->k=='W'?t&&t>=50676&&t<=50686:x->k=='C'?ds>0&&ds<1000:ds>=9000; if(!good) continue; int ok=1; for(;i<off+30;i++){ pm_step(q,s->b[S+i][0]&15,0); K z=key(q); if(memcmp(&z,&x->KR[i-off],sizeof z)){ ok=0; break; } } if(!ok) continue;
    int dup=0; for(int z=0;z<seen;z++) dup|=Ts[z]==t; if(dup) continue; Ts[seen++]=t; x->hits++; m=*ps; w=w8; total=t8; for(int k=0;k<3;k++) st(s3[k],0); for(i=off+1;i<off+4;i++) st(s3[2],0); printf("  level %d event %d: entry %d, T %d, sticks %02X %02X %02X, points before %ld, now %ld\\n",L,e+1,w8+2,t,s3[0],s3[1],s3[2],t8,total);
    if(e==nev-1){ char f[500]; sprintf(f,"%s.short",OUTF); FILE*h=fopen(f,"wb"); fwrite(o,2,w,h); for(int z=off+4;z<off+30;z++) fwrite(s->b[S+z],2,1,h); fclose(h); }
    okk=solve(e+1,L,off+4,t0); }
  free(ps); free(q); return okk&&!quit; }
'''
m='''int main(int c,char**v){ rom_load(); setbuf(stdout,0); load(&P,v[1]); OUTF=v[3]; if(getenv("STOP")) stopl=atoi(getenv("STOP")); FILE*f=fopen(v[2],"r"); if(!f) return 2; char fn[400],kd; int L,ed; while(fscanf(f,"%d %399s %d %c",&L,fn,&ed,&kd)==4){ if(!AS[L]){ AS[L]=calloc(1,sizeof(SRC)); load(AS[L],fn); } if(ed){ static M q; SRC*s=AS[L]; int ev=-1; pm_reset(&q,0xED); for(int i=0;i<s->E[L];i++){ int d=MB(&q,0x4E0E); pm_step(&q,s->b[i][0],s->b[i][1]); if(i>s->S[L]&&d==ed-1&&MB(&q,0x4E0E)==ed) ev=i; } if(ev<0){ printf("level %d: no dot %d\\n",L,ed); return 1; } EV[nev].L=L; EV[nev].d=ed; EV[nev].k=kd; EV[nev++].off=ev-s->S[L]; printf("level %d: event at dot %d in frame %d of the level\\n",L,ed,ev-s->S[L]+1); } } fclose(f);
  int c0=c>4?atoi(v[4]):720,nc=c>5?atoi(v[5]):60,done=0; for(int x=0;x<nc&&!done;x++){ memset(o,0,sizeof o); w=0; total=0; pm_reset(&m,0xED); start(c0+x,20); printf("coin %d\\n",c0+x); nrest=quit=0; done=solve(0,1,0,total); } for(int e=0;e<nev;e++) printf("level %d dot %d: %ld hits, largest T %d\\n",EV[e].L,EV[e].d,EV[e].hits,EV[e].best); if(!done){ printf("no game\\n"); return 1; }
  L=EV[nev-1].L+1; for(;L<256&&L<=stopl;L++) if(!rest(L,0,total)){ printf("level %d differs\\n",L); return 1; } printf("after level %d: total %ld, lives %d\\n",L-1,total,MB(&m,0x4E14));
'''
i=s.index("  if(stopl>=256)",b)
s=s[:a]+new+m+s[i:]
s=s.replace("// multigame PERFECT PLAN OUT","// multigame2 (made by tools/mk2.py): as multigame, but a level may have several events (several plan lines with the same level and source, in the order of the dots)\n// multigame PERFECT PLAN OUT",1)
open('src/multigame2.c','w').write(s)
