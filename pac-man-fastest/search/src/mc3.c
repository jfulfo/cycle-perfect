// mc3 START.bin SECS SEED: model3 against the emulator from the start of a level, random sticks; every byte of 4D00-4DFF (listed scratch bytes excepted), 4E0C-4E12 and the dots after every frame
#include "model3.h"
#include <time.h>
static u32 rs=1; static u32 rnd(void){ rs^=rs<<13; rs^=rs>>17; rs^=rs<<5; return rs; }
int main(int c,char**v){ rom_load(); M m0,m; FILE*f=fopen(v[1],"rb"); fread(&m0,sizeof m0,1,f); fclose(f); m3_init(&m0); rs=atoi(v[3])*7919+1; time_t t0=time(0); int secs=atoi(v[2]); static u8 ign[256]; for(int a=0;a<256;a++) ign[a]=(a>=0x3b&&a<=0x3b)||(a>=0x3d&&a<=0x45)||a==0xc7||a==0xc8||a==0xb5||a==0xce||a==0xcf;
 long fr=0,bad=0,runs=0,deaths=0,fru=0,maxd=0; while(time(0)-t0<secs){ m=m0; G g; g_load(&g,&m); runs++; int d=J_L; int slow=rnd()%3?9:3; int f1=0; for(int i=0;;i++){ if(rnd()%slow==0) d=1<<(rnd()&3); EV ev; int r=gframe(&g,d,&ev); pm_step(&m,d,0); fr++; if(ev.fruit) fru++;
   if(r==DEAD){ deaths++; if(!MB(&m,0x4DA5)) bad++,printf("model dead, game not\n"); break; } if(MB(&m,0x4DA5)){ bad++; printf("game dead, model not\n"); break; } if(g.e[0x0e]==244) break; if(g.e[0x0e]>maxd) maxd=g.e[0x0e];
   if(MB(&m,0x4DD4)&&!g.d[0xD4]) bad++,printf("fruit\n"); if(!MB(&m,0x4DD4)&&g.d[0xD4]){ g.d[0xD4]=0; g.d[0xD2]=g.d[0xD3]=0; } else if(MB(&m,0x4DD4)) g.d[0xD4]=MB(&m,0x4DD4);
   int n=0; for(int a=0;a<256;a++) if(!ign[a]&&g.d[a]!=MB(&m,0x4D00+a)){ if(bad<8) printf(" 4D%02X model %02X game %02X (frame %d)",a,g.d[a],MB(&m,0x4D00+a),i); n++; } for(int a=0x0c;a<=0x12;a++) if(g.e[a]!=MB(&m,0x4E00+a)) n++; for(int k=0;k<244;k++) if((g.dots[k>>3]>>(k&7)&1)!=(m.mem[DOTA[k]]!=0x40)) n++; if(n){ bad++; if(bad<9) printf("\n"); break; } } }
 printf("%ld frames, %ld plays, %ld deaths, most dots %ld, fruits %ld, mismatches %ld\n",fr,runs,deaths,maxd,fru,bad);
 { G q; g_load(&q,&m0); EV ev; clock_t t=clock(); long n=0; for(int i=0;i<30000;i++){ G w=q; int d=2; for(int k=0;k<100;k++){ if(rnd()%9==0) d=1<<(rnd()&3); n++; if(gframe(&w,d,&ev)) break; } } printf("speed %.2f million frames/s\n",n/1e6/((double)(clock()-t)/CLOCKS_PER_SEC)); } }
