// Does DIR/in.bin, played from power-on, lead to the state in DIR/ck.bin?    usage: replay ROM DIR ALIGN PARITY FLAG RULE     build with -DRUN='"..."' for checkpoints of another builder version
#define main builder_main
#ifndef RUN
#define RUN "run.cpp"
#endif
#include RUN
#undef main
int main(int c,char**v){ if(c<7||!load_rom(v[1])) return 1; game_init(); std::string d=v[2]; Nes::parx=atoi(v[4]); Nes::brq=atoi(v[6]); static Ck G; FILE*f=fopen((d+"/ck.bin").c_str(),"rb"); if(!f||fread((void*)&G,sizeof G,1,f)!=1||fgetc(f)!=EOF){ puts("cannot read ck.bin"); return 1; } fclose(f); f=fopen((d+"/in.bin").c_str(),"rb"); static Nes n; n.power(0,atoi(v[3])); n.vbl=atoi(v[5]); long k=0,ev=0; bool a=G.offA==0;
  for(;k<G.inlen;k++){ if(k==G.offA){ Nes q=n,w=G.a; q.viol=w.viol=0; q.viol_pc=w.viol_pc=0; a=!memcmp((void*)&q,(void*)&w,sizeof q); } int b=fgetc(f); if(b==EOF) break; PLAY(n,b); if(n.viol&~V_LATEOAM){ if(!ev++) printf("bad event %X at picture %ld, pc %04X\n",n.viol,k+1,n.viol_pc); } n.viol=0; }
  Nes g=G.n; g.viol=n.viol=0; g.viol_pc=n.viol_pc=0; bool same=k==G.inlen&&!memcmp((void*)&g,(void*)&n,sizeof n); printf("%s: checkpoint at stage %d after %ld inputs; in.bin from power-on plays %ld of them, %ld bad events, loop start %s, end: %s\n",d.c_str(),G.stage,G.inlen,k,ev,a?"same":"DIFFERENT",same?"the SAME state":"ANOTHER state"); return same&&a&&!ev?0:9; }
