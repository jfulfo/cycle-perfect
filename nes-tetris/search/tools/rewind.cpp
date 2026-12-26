// Rebuilds the builder's state at an earlier piece by replaying the movie made so far, and measures what steers the overrun count.
// usage: rewind ROM OLDDIR NEWDIR LEFT [LEFT...]   reads OLDDIR/gate.bin and in.bin (never writes there); writes NEWDIR/ck_LEFT.bin with LEFT pieces to go
#define main builder_main
#include "run.cpp"
#undef main
int main(int c,char**v){ if(!load_rom(v[1])) return 1; game_init(); Nes::brq=0; std::string o=v[2],w=v[3]; static Ck G; FILE*f=fopen((o+"/gate.bin").c_str(),"rb"); if(!f||fread(&G,sizeof G,1,f)!=1) return 1; fclose(f); NP=44000*32;
  f=fopen((o+"/in.bin").c_str(),"rb"); fseek(f,G.offA0,SEEK_SET); static Nes n; n=G.a0; Track t; memset(&t,0,sizeof t); u8 cnt=n.ram[0x1A]; long F=0,lag0=n.lag_n; GS g=gs_of(n.ram); long bl=0,b1=0,b2=0,b3=0,bh=0; long N=G.inlen-G.offA0;
  static double cnts[256][5],lags[256][5]; long fl=0;
  for(long k=0;k<N;k++){ int b=fgetc(f); if(b==EOF) return 2; n.frame_run(b); F++; if(n.ram[0x1A]==cnt||n.ram[0x68]!=1) continue;
    GS e=gs_of(n.ram); long S=F-fl; fl=F; int steps=((e.ri-g.ri)%32767+32767)%32767; int rr=(int)(steps-S); if(rr<0||rr>1){ printf("piece %ld: %d random steps in %ld frames\n",t.pieces,steps,S); return 3; } int ln=((popb(g.b)+4-popb(e.b))/10); long L=n.lag_n-lag0; lag0=n.lag_n;
    t.pieces++; t.types[TYPEOF[e.cur]]++; if(ln){ t.clears[ln]++; } t.lines+=ln; t.rer+=rr; t.frames=F; cnts[g.lv][ln]++; lags[g.lv][ln]+=L; bl+=L; b1+=ln==1; b2+=ln==2; b3+=ln==3; bh+=g.lv>=187&&g.lv<245?ln==2:0;
    if(t.pieces%10000==0){ printf("B %ld %ld %ld %ld %ld %ld %d\n",t.pieces,bl,b1,b2,b3,bh,e.lv); bl=b1=b2=b3=bh=0; }
    for(int a=4;a<c;a++) if(NP-t.pieces==atol(v[a])){ static Ck K2; K2=G; K2.n=n; K2.n.viol=0; K2.t=t; K2.inlen=G.offA0+F; K2.gated=0; K2.lage=0; f?0:0; FILE*q=fopen((w+"/ck_"+v[a]+".bin").c_str(),"wb"); fwrite(&K2,sizeof K2,1,q); fclose(q); printf("written: %s pieces left, level %d, movie %ld, predicted error %d\n",v[a],e.lv,K2.inlen,0); }
    cnt=e.cnt; g=e; }
  printf("at the saved point: pieces %ld/%ld lines %ld/%ld rerolls %ld/%ld frames %ld/%ld",t.pieces,G.t.pieces,t.lines,G.t.lines,t.rer,G.t.rer,t.frames,G.t.frames); bool ok=!memcmp(&t,&G.t,sizeof t); for(int i=0;i<7;i++) printf(" %ld/%ld",t.types[i],G.t.types[i]); for(int i=1;i<5;i++) printf(" c%d %ld/%ld",i,t.clears[i],G.t.clears[i]);
  int d=diffstate(G.n,n,true); printf("\ncounters %s, machine state differs in %d places, overrun counter %u/%u\n",ok?"EQUAL":"DIFFERENT",d,(unsigned)n.lag_n,(unsigned)G.n.lag_n);
  auto grp=[&](const char*s,int a,int b){ printf("levels %s: overrun frames per",s); for(int l=0;l<4;l++){ double C=0,L=0; for(int i=a;i<=b;i++){ C+=cnts[i][l]; L+=lags[i][l]; } printf("  %d-line landing %.3f (%.0f)",l,C?L/C:0,C); } puts(""); };
  grp("0-153",0,153); grp("154-186",154,186); grp("187-215",187,215); grp("216-244",216,244); grp("245",245,245); grp("246-255",246,255); return !(ok&&!d); }
