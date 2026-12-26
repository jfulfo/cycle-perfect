// Movies start at power-on: NAME.in = 2 bytes per frame (IN0, IN2), NAME.poke = lines "frame address value" (done after that many frames).
#ifndef MOVIE_H
#define MOVIE_H
#define G(q,a) ((q)->ram[(a)-0x6000])
typedef struct { u8*b; int n,cap; } Mv;
static void mv_add(Mv*v,int a,int b){ if(v->n==v->cap){ v->cap=v->cap?v->cap*2:4096; v->b=realloc(v->b,v->cap*2); } v->b[2*v->n]=a; v->b[2*v->n+1]=b; v->n++; }
static void mv_fr(M*m,Mv*v,int a,int b){ m->in0=a; m->in2=b; if(v) mv_add(v,a,b); dk_frame(m); }
static int pk[8][3],npk;
// coin after `coin` frames, start 36 frames later; if level: poke level and screen list while "how high" is shown; run to the first play frame
static void mv_start(M*m,Mv*v,int coin,int level,int pos){ dk_reset(m,0x80); while(v->n<coin) mv_fr(m,v,0,0); for(int i=0;i<6;i++) mv_fr(m,v,0,0x80); for(int i=0;i<30;i++) mv_fr(m,v,0,0); for(int i=0;i<6;i++) mv_fr(m,v,0,4);
  while(!(G(m,0x6005)==3&&G(m,0x600A)==8)) mv_fr(m,v,0,0);
  if(level){ int p[4][2]={{0x6229,level},{0x622A,(0x73+pos)&255},{0x622B,0x3A},{0x6227,ROM[0x3A73+pos]}}; for(int i=0;i<4;i++){ G(m,p[i][0])=p[i][1]; pk[npk][0]=v->n; pk[npk][1]=p[i][0]; pk[npk++][2]=p[i][1]; } }
  while(G(m,0x600A)!=0x0C) mv_fr(m,v,0,0); }
static void mv_save(Mv*v,const char*name){ char fn[300]; snprintf(fn,300,"%s.in",name); FILE*f=fopen(fn,"wb"); fwrite(v->b,2,v->n,f); fclose(f); if(npk){ snprintf(fn,300,"%s.poke",name); f=fopen(fn,"w"); for(int i=0;i<npk;i++) fprintf(f,"%d %d %d\n",pk[i][0],pk[i][1],pk[i][2]); fclose(f); } }
#endif
